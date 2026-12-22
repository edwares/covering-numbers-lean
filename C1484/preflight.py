"""Static project checks. Python 3.11 or later, standard library only."""
from pathlib import Path
import json
import os
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
TARGET = "covering_14_8_4"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(rb"^(?:public )?(?:meta )?import ([A-Za-z0-9_.]+)", re.M)
BAD = re.compile(rb"\b(?:sorry|admit|native_decide|sorryAx|ofReduceBool)\b|^\s*(?:public )?axiom\s", re.M)


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


def inputs():
    for directory, names, files in os.walk(ROOT):
        names[:] = sorted(n for n in names if n not in {".lake", ".git", "__pycache__"})
        d = Path(directory)
        for name in names + files:
            require(not (d / name).is_symlink(), f"Symlink at {d / name}")
        for name in sorted(files):
            yield d / name


def source(module):
    return ROOT.joinpath(*module.split(".")).with_suffix(".lean")


def deps(module):
    # All files here use one import per line before any declaration.
    with source(module).open("rb") as f:
        return [item.decode() for item in IMPORT.findall(f.read(16384))]


def build_order(*roots):
    done, visiting, result = set(), set(), []

    def visit(name):
        if name in done:
            return
        require(name not in visiting, f"Import cycle at {name}")
        require(source(name).is_file(), f"Missing module {name}")
        visiting.add(name)
        for dep in deps(name):
            if source(dep).is_file():
                visit(dep)
            else:
                require(dep.split(".")[0] in {"Lean", "Mathlib", "Std", "Init"},
                        f"Missing local import {dep}")
        visiting.remove(name)
        done.add(name)
        result.append(name)

    for root in roots:
        visit(root)
    return result


def check():
    files = list(inputs())
    total = sum(p.stat().st_size for p in files)
    require(total <= 500 * 1024**2, "Project exceeds 500 MiB")
    lengths = {}
    for f in files:
        if f.suffix != ".lean":
            continue
        data = f.read_bytes()
        n = data.count(b"\n") + int(not data.endswith(b"\n"))
        lengths[f] = n
        require(data.startswith(b"module\n") and n <= 10000, f"Header or length problem in {f}")
        hits = BAD.findall(data)
        require(hits == ([b"sorry"] if f == source("Challenge") else []),
                f"Unexpected placeholder, axiom or unchecked test in {f}")

    ch = source("Challenge")
    require(ch.stat().st_size <= 100 * 1024 and lengths[ch] <= 1000, "Challenge too large")
    require(deps("Challenge") == ["Mathlib.Data.Finset.Card", "Mathlib.Data.Fintype.Fin"],
            "Unexpected Challenge imports")
    require("Challenge" not in build_order("Solution"), "Proof depends on the Challenge")
    require("Challenge" not in build_order("LeapsInBounds.Proofs.C1484"),
            "Leaps proof depends on the Challenge")
    order = build_order("Challenge", "Solution", "Audit", "AuditCatalog", "LeapsInBounds.Proofs.C1484")
    require({source(m) for m in order} == set(lengths), "Source outside the checked import graph")

    def statement(name):
        s = source(name).read_text(encoding="utf-8")
        start = s.index(f"theorem {TARGET} :")
        return s[start:s.index(":= by", start)]

    require(statement("Challenge") == statement("Solution"), "Public statements differ")
    config = json.loads((ROOT / "comparator.json").read_text())
    expected = {"challenge_module": "Challenge", "solution_module": "Solution",
                "theorem_names": [TARGET], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
    require(config == expected and set(config["permitted_axioms"]) == ALLOWED, "Unexpected Comparator config")
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text())
    require(lake["defaultTargets"] == ["Solution"], "Unexpected default target")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    require(manifest["name"] == lake["name"], "Manifest package differs")
    for package in manifest["packages"]:
        require(package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", package["rev"]),
                f"Unpinned dependency {package['name']}")
        require(re.fullmatch(r"https://github.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", package["url"]),
                f"Unexpected repository URL for {package['name']}")
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    require(mathlib["inputRev"] == lake["require"][0]["rev"] == "v4.36.0", "Unexpected Mathlib version")
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "Unexpected Lean version")
    require((ROOT / "formalization.yaml").stat().st_size <= 256 * 1024, "Oversized metadata")
    require((ROOT / "LICENSE").read_text().startswith("MIT License\n"), "Missing MIT licence")
    longest = max(lengths, key=lengths.get)
    print(f"Project size {total:,} bytes, {len(lengths)} Lean files. All use the module system.")
    print(f"Longest file {longest.relative_to(ROOT)} has {lengths[longest]:,} lines.")
    print(f"Challenge has {lengths[ch]} lines and {ch.stat().st_size} bytes. Statements identical.")
    print(f"Proof graph has {len(build_order('Solution'))} local modules, independent of Challenge.")
    print(f"Comparator targets {TARGET}. All {len(manifest['packages'])} Git revisions pinned.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--mathlib-imports"]:
        print(*sorted({d for m in build_order("Solution", "Challenge", "Audit", "AuditCatalog", "LeapsInBounds.Proofs.C1484")
                       for d in deps(m) if d.startswith("Mathlib.")}), sep="\n")
    elif not sys.argv[1:]:
        check()
    else:
        raise SystemExit("Usage: python3 preflight.py [--mathlib-imports]")
