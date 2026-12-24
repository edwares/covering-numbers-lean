"""Check the published lower bound with the unmodified Leaps in Bounds checker.

Run through verify.sh with LEAPS=1 or LEAPS=/path/to/a/local/upstream/clone.
The checker replays LeapsInBounds.Proofs.C1484 and walks the dependency
graph for axioms. The project build and exported kernel replay check the
large proof imported from Solution separately.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from preflight import ROOT, require

UPSTREAM = "https://github.com/daniel-munro/leaps-in-bounds.git"
REV = "14e8c25cb9b6b4b2600d0d7e2f0927f4baa4d52d"
CHECKER_SHA256 = "671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd"
STATEMENT = Path("LeapsInBounds/Statements/CoveringDesign.lean")


def check():
    os.chdir(ROOT)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        local = os.environ.get("LEAPS", "1")
        if local == "1":
            repo = work / "upstream"
            subprocess.run(["git", "init", "--bare", "-q", repo], check=True)
            subprocess.run(["git", "-C", repo, "fetch", "--depth=1", "-q", UPSTREAM, REV],
                           check=True)
        else:
            repo = Path(local).resolve()

        def pinned(path):
            return subprocess.check_output(["git", "-C", repo, "show", f"{REV}:{path}"])

        require(pinned("formal/lean-toolchain") == (ROOT / "lean-toolchain").read_bytes(),
                "Lean toolchain differs from Leaps in Bounds")
        require(pinned("formal/" + STATEMENT.as_posix()) == (ROOT / STATEMENT).read_bytes(),
                "CoveringDesign.lean differs from Leaps in Bounds")
        checker = work / "check_lean.lean"
        code = pinned("scripts/check_lean.lean")
        require(hashlib.sha256(code).hexdigest() == CHECKER_SHA256, "Unexpected checker")
        checker.write_bytes(code)
        print(f"Statement, toolchain and checker match Leaps in Bounds at {REV}.", flush=True)
        spec = ROOT / "leaps.json"
        require(json.loads(spec.read_bytes()) == [{
            "id": "covering-design-14-8-4-lower-24",
            "statementModule": "LeapsInBounds.Statements.CoveringDesign",
            "statement": "LeapsInBounds.CoveringDesign.LowerBound",
            "args": [14, 8, 4, 24],
            "proofModule": "LeapsInBounds.Proofs.C1484",
            "theorem": "C1484.leaps_lower24",
        }], "Unexpected certificate request")
        # check_lean.lean reports failed certificates in JSON even on exit 0.
        result = subprocess.check_output(["lean", "--run", checker, spec], text=True)
        require(json.loads(result) == {}, f"Leaps checker reported errors: {result}")
        print("PASS C1484.leaps_lower24 : LeapsInBounds.CoveringDesign.LowerBound 14 8 4 24")


if __name__ == "__main__":
    check()
