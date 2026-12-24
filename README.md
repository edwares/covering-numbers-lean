# Covering numbers in Lean

A covering design on $v$ points consists of blocks of size $k$ such that each set of $t$ points occurs in some block. The covering number $C(v,k,t)$ is the minimum possible number of blocks.

| Exact value | Lean statement | Proof | Details |
|---|---|---|---|
| **C(14,8,4) = 24** | [Challenge](https://github.com/edwares/covering-numbers-lean/blob/3672812269d3599c38a43ef4f5851eb035008a88/C1484/Challenge.lean) | [Solution](https://github.com/edwares/covering-numbers-lean/blob/3672812269d3599c38a43ef4f5851eb035008a88/C1484/Solution.lean) | [Hexagon 2612.05802v1](https://hexagonmath.org/2612.05802v1) · [Accepted certificate](https://github.com/daniel-munro/leaps-in-bounds/blob/301635b7f405acbd52ab9a61d1775a3a660068c5/certificates/covering-design/covering-design-14-8-4-lower-24.yml) |
| **C(17,9,4) = 28** | [Challenge](C1794/Challenge.lean) | [Solution](C1794/Solution.lean) | [Hexagon 2612.05816v1](https://hexagonmath.org/2612.05816v1) |
| **C(2k−1,k,3)** = 13 for 7 ≤ k ≤ 9 and 14 for k ≥ 10 | [Statement check](TripleCoverings/Audit.lean) | [Family](TripleCoverings/TripleCover/Family.lean) | [Proof outline and verification](TripleCoverings/README.md) |
| **C(2k−1,k,4) = 30** for k ≥ 16 and k mod 8 ∈ {0,1,5,7} | [Statement checks](ThirtyBlocks/checks/Expected.lean) | [QuadThirty](ThirtyBlocks/lean/LeapsInBounds/Proofs/QuadThirty.lean) | [Hexagon 2612.06762v1](https://hexagonmath.org/2612.06762v1) · [Zenodo v1.0](https://doi.org/10.5281/zenodo.25581730) |

Standalone proofs use separate Lake projects with pinned dependencies. Follow each project’s reproduction instructions. The historical counting batch reproduces against a pinned upstream Leaps in Bounds checkout.

- [C1484](https://github.com/edwares/covering-numbers-lean/blob/3672812269d3599c38a43ef4f5851eb035008a88/C1484/README.md) proves optimality of R. Belic’s 1997 construction. The lower bound was accepted in [Leaps in Bounds #705](https://github.com/daniel-munro/leaps-in-bounds/pull/705) on 23 December 2026 as author-attested Lean evidence, rather than independently verified by Leaps in Bounds. Eric Dwares directed the primarily AI-generated work using OpenAI ChatGPT and Codex. The proof builds on Rob Gardiner’s formalization and Daniel Munro’s statement library.

  Reproduce on Linux with Lean and Lake 4.36.0, Git, Bash and Python 3.11+:

  ```sh
  git clone https://github.com/edwares/covering-numbers-lean.git
  cd covering-numbers-lean
  git checkout 3672812269d3599c38a43ef4f5851eb035008a88
  cd C1484 && LEAPS=1 EXPORTS=0 bash verify.sh
  ```

- [C1794](C1794/README.md) includes a challenge file with one intentional placeholder for comparison. The proof builds independently of that file.
- [TripleCoverings](TripleCoverings/README.md) proves the full family in Lean and includes separate Python checks of the finite computations.

- [ThirtyBlocks](ThirtyBlocks/README.md) also proves C(2k−1,k,4) ≥ 29 for k ≥ 10 and ≥ 30 for k ≥ 16. The published supplement records successful local replay. It is outside the current Leaps in Bounds range; no submission is claimed. See [release provenance](ThirtyBlocks/RELEASE.md).

## Other completed formalizations

- [Counting](Counting/README.md): 38 previously known lower bounds, of which 25 matched upper witnesses at the historical checkpoint. Includes the 27 certificates from [#694](https://github.com/daniel-munro/leaps-in-bounds/pull/694) and C(15,8,4) ≥ 29 from [#712](https://github.com/daniel-munro/leaps-in-bounds/pull/712); the other ten are recorded separately.
- [ResidualCapacity](ResidualCapacity/README.md): a reusable Lean library for recursive counting, two-catalogue exclusion and degree surplus, with [local replay evidence](ResidualCapacity/RELEASE.md).

Code is offered under the [MIT license](LICENSE), except content with its own explicit terms (such as the CC BY 4.0 Thirty Blocks supplement). The statement library from Leaps in Bounds retains its original copyright notice. The publications and data linked here have their own terms.
