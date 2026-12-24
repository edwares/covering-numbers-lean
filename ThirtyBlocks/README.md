# Thirty blocks for quadruple coverings on 2k−1 points

Eric Dwares · Supplement 1.0

For k ≥ 10 the lower bound is 29, and for k ≥ 16 it is 30. For k ≥ 16 with k modulo 8 in {0,1,5,7} the lower and upper bounds agree at 30. These results concern C(2k−1,k,4). The cases k = 13 and 15 are left at 29–30.

## Quick numerical checks

From the extracted supplement directory on Linux, with Python 3.10 or later, Bash, GNU coreutils, diff and g++ with C++17 support, run

```sh
sha256sum -c SHA256SUMS
bash check.sh
```

Use ordinary Python with assertions enabled. The script works in temporary storage, recompiles the instrumented search and compares all six outputs with the included logs. For a single check, change into checks and run the desired .py file there.

| Files | What is tested |
|---|---|
| geometry/six and checks/constructions.py | Each file contains 30 blocks, one block per row, with labels starting at 1. All 2,514,546 quadruples across the six instances are covered. These tests supply upper witnesses only. |
| checks/certificate.py | Reads QuadTable, QuadRows and QuadTree. Checks the local certificate rows, orbit representatives and extensions, including 604 reachable representatives and 1,278,686 labelled systems. |
| checks/links.py and checks/appendix.py | Finite stress tests of link compatibility, incidence counts, coefficients and matching cases. These do not establish the entire hand proof. |
| independent/marked.py | Tests 512 marks and 1,232 pencil comparisons in the two-link reduction at k = 17. |
| independent/standalone.cpp and independent/replay_extra.py | Separate finite octet argument. The instrumented replay checks 10,838 integer witnesses and two affine leaves. See [Methods.md](independent/Methods.md) for logical coverage and assumptions. |

## Lean build and replay

Install Lean through Elan. The files in lean pin Lean 4.36.0 and the Mathlib dependency graph. The first run needs network access to fetch dependencies or an equivalent prepared cache. The commands below assume Linux and a shell permitting the indicated stack size.

```sh
cd lean
lake exe cache get
ulimit -s 262144
lake env python3 ../replay.py
```

The driver builds the statement module and 27 proof modules in topological order under a fresh temporary directory. The large generated modules can take several minutes without output. The two generated Lean sources contain the certificates themselves. No compiled project objects or external proof loaders are required. The release test used a prepared Mathlib cache at the pinned revision, with its library paths supplied directly to the driver.

The main declarations in LeapsInBounds/Proofs/QuadThirty.lean are lower29, lower and exactFamily. BranchChecks.lean includes statement examples and axiom reports. The checks/Expected.lean definitions use explicit elementwise containment. Compare.lean compares definitions and types, traverses dependencies and performs 21 claim checks with six polarity controls. Recheck.lean replays the project declarations over the imported libraries, checking that no retained declaration refers to the five excluded compiler helpers. Expected final output includes “PASS replay and lookup of 5506 constants”.

## Evidence and limitations

The Lean claims cover the thresholds and exact family, including k = 17, 21, 25, 29, 33 and 37. They do not formalize the unrestricted weighted octet lemma, the hand classification of split links, or the particular merger construction and its necessity proof. Those arguments are in the paper. Only propext, Classical.choice and Quot.sound occur in the target axiom closures.

The Lean replay trusts the installed kernel and library objects. The separate historical Nanoda check covers the exported target dependencies, including library declarations. The 12,794 declarations in logs/nanoda-extract.log have a different scope from the project-only replay. That file is an output excerpt from an earlier local check, with the timing footer removed. The export and Nanoda binary are not included. Earlier optional lean4lean and parallel leanchecker attempts failed and are not counted as successful checks.

AI agents developed and reviewed the arguments and code at the contributor's direction.

## Attribution

The statement file lean/LeapsInBounds/Statements/CoveringDesign.lean matches [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/22e9f80d262db710717d876bfe548e08340c7a94/formal/LeapsInBounds/Statements/CoveringDesign.lean). Its MIT notice is included in LEAPS-LICENSE.txt. Mathlib and the Lean toolchain are separate dependencies.

The fresh compilation, statement checks and replay are recorded in logs/lean-replay.log. Temporary build paths are abbreviated as <build>.
