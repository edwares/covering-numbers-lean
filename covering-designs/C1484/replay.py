"""Run inside 'lake env' after retrieving the Mathlib dependencies."""
from pathlib import Path
import os
import subprocess
import tempfile
import time

from preflight import ROOT, TARGET, build_order, source


# Lake 4.36.0, Lake/CLI/Check.lean, compareIt, builtinTargets and
# primitiveTargets. Both streams must include the kernel primitives and
# allowed axioms even when the target theorem does not use them all.
EXPORT_TARGETS = (
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
    TARGET, "propext", "Quot.sound", "Classical.choice",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div",
    "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor",
    "Nat.shiftLeft", "Nat.shiftRight", "String.ofList", "Char.ofNat",
    "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
)


def run():
    os.chdir(ROOT)
    env = os.environ.copy()
    mode = env.get("BUILD", "serial")
    if mode not in ("serial", "lake"):
        raise SystemExit("BUILD must be serial or lake")
    exports = env.get("EXPORTS", "1")
    if exports not in ("0", "kernel", "1"):
        raise SystemExit("EXPORTS must be 0, kernel or 1")
    start = time.monotonic()

    def execute(*cmd, **options):
        print("+", *cmd, flush=True)
        subprocess.run(cmd, env=env, check=True, **options)

    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="local-") as tmp:
        tmp = Path(tmp)
        if mode == "serial":
            env["LEAN_PATH"] = str(tmp) + os.pathsep + env.get("LEAN_PATH", "")
            modules = build_order("Challenge", "Solution", "LeapsInBounds.Proofs.C1484")
            for i, name in enumerate(modules, 1):
                rel = source(name).relative_to(ROOT)
                dest = tmp / rel.with_suffix(".olean")
                dest.parent.mkdir(parents=True, exist_ok=True)
                print(f"[{i}/{len(modules)}] {name}", flush=True)
                execute("lean", "-o", dest, rel)
        else:
            execute("lake", "build", "Challenge", "Solution", "LeapsInBounds.Proofs.C1484")

        execute("lean", "Audit.lean")
        execute("lean", "AuditCatalog.lean")
        if env.get("LEAPS"):
            for name in ("Exact", "Solution"):
                execute("leanchecker", "--verbose", name)
            execute("python3", "-B", "check_leaps.py")
        print(f"Local elaboration and audits passed in {time.monotonic() - start:.1f} s.", flush=True)
        if exports == "0":
            print("Export, Comparator and independent replay were skipped.")
            return

        challenge, solution = tmp / "Challenge.ndjson", tmp / "Solution.ndjson"
        for name, dest in (("Challenge", challenge), ("Solution", solution)):
            with dest.open("wb") as output:
                execute("leanexport", name, "--", *EXPORT_TARGETS, stdout=output)
            if not dest.stat().st_size:
                raise RuntimeError(f"Empty export of {name}")

        if exports == "kernel":
            execute("leanchecker", "--from-export", solution)
            print("Lean kernel replay passed. Comparator and con-ron were skipped.")
            return
        execute("lake", "comparator", "--config", "comparator.json",
                "--challenge-from-export", challenge, "--solution-from-export", solution)
        execute(env.get("CON_RON", "con-ron"), "--verified", "--jobs=1", solution)
        print("Local Comparator and con-ron replay passed.")


if __name__ == "__main__":
    run()
