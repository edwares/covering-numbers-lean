# Covering numbers in Lean

A covering design on $v$ points consists of blocks of size $k$ such that each set of $t$ points occurs in some block. The covering number $C(v,k,t)$ is the minimum possible number of blocks.

| Exact value | Lean statement | Proof | Paper |
|---|---|---|---|
| **C(17,9,4) = 28** | [Challenge](C1794/Challenge.lean) | [Solution](C1794/Solution.lean) | [Hexagon 2612.05816v1](https://hexagonmath.org/2612.05816v1) |

Each result has a separate Lake project with pinned dependencies, a short mathematical statement and an accompanying proof. To check the first result start with the [verification instructions and proof outline](C1794/README.md). The only deliberate placeholder is in the statement presented for comparison. The proof builds independently of that file.

Code is offered under the [MIT license](LICENSE). The statement library from Leaps in Bounds retains its original copyright notice. The publications and data linked here have their own terms.
