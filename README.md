# Covering numbers in Lean

A covering design on $v$ points consists of blocks of size $k$ such that each set of $t$ points occurs in some block. The covering number $C(v,k,t)$ is the minimum possible number of blocks.

| Exact value | Lean statement | Proof | Details |
|---|---|---|---|
| **C(14,8,4) = 24** | [Challenge](C1484/Challenge.lean) | [Solution](C1484/Solution.lean) | [Hexagon 2612.05802v1](https://hexagonmath.org/2612.05802v1) |
| **C(17,9,4) = 28** | [Challenge](C1794/Challenge.lean) | [Solution](C1794/Solution.lean) | [Hexagon 2612.05816v1](https://hexagonmath.org/2612.05816v1) |
| **C(2k−1,k,3)** = 13 for 7 ≤ k ≤ 9 and 14 for k ≥ 10 | [Statement check](TripleCoverings/Audit.lean) | [Family](TripleCoverings/TripleCover/Family.lean) | [Proof outline and verification](TripleCoverings/README.md) |

Each result has a separate Lake project with pinned dependencies. Run the verification commands from the directory for the result you want to check.

- [C1484](C1484/README.md) proves optimality of Belic’s 24 blocks. The [lower bound](C1484/LeapsInBounds/Proofs/C1484.lean) uses the exact statement required by Leaps in Bounds.
- [C1794](C1794/README.md) includes a challenge file with one intentional placeholder for comparison. The proof builds independently of that file.
- [TripleCoverings](TripleCoverings/README.md) proves the full family in Lean and includes separate Python checks of the finite computations.

Code is offered under the [MIT license](LICENSE). The statement library from Leaps in Bounds retains its original copyright notice. The publications and data linked here have their own terms.
