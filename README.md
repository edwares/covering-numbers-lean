# Mathematical proofs in Lean

This repository collects Eric Dwares’s completed Lean formalizations across mathematics. Each package retains its own toolchain, dependencies, attribution and verification evidence. External acceptance is not a prerequisite for inclusion. Compilation, local kernel replay, external attestation and independent verification are distinct statuses; consult each package's documentation.

## Covering designs

A covering design on $v$ points consists of blocks of size $k$ such that each set of $t$ points occurs in some block. The covering number $C(v,k,t)$ is the minimum possible number of blocks.

| Exact value | Lean statement | Proof | Details |
|---|---|---|---|
| **C(14,8,4) = 24** | [Challenge](https://github.com/edwares/math-proofs-lean/blob/3672812269d3599c38a43ef4f5851eb035008a88/C1484/Challenge.lean) | [Solution](https://github.com/edwares/math-proofs-lean/blob/3672812269d3599c38a43ef4f5851eb035008a88/C1484/Solution.lean) | [Hexagon 2612.05802v1](https://hexagonmath.org/2612.05802v1) · [Accepted certificate](https://github.com/daniel-munro/leaps-in-bounds/blob/301635b7f405acbd52ab9a61d1775a3a660068c5/certificates/covering-design/covering-design-14-8-4-lower-24.yml) |
| **C(17,9,4) = 28** | [Challenge](covering-designs/C1794/Challenge.lean) | [Solution](covering-designs/C1794/Solution.lean) | [Hexagon 2612.05816v1](https://hexagonmath.org/2612.05816v1) |
| **C(2k−1,k,3)** = 13 for 7 ≤ k ≤ 9 and 14 for k ≥ 10 | [Statement check](covering-designs/TripleCoverings/Audit.lean) | [Family](covering-designs/TripleCoverings/TripleCover/Family.lean) | [Proof outline and verification](covering-designs/TripleCoverings/README.md) |
| **C(2k−1,k,4) = 30** for k ≥ 16 and k mod 8 ∈ {0,1,5,7} | [Statement checks](covering-designs/ThirtyBlocks/checks/Expected.lean) | [QuadThirty](covering-designs/ThirtyBlocks/lean/LeapsInBounds/Proofs/QuadThirty.lean) | [Hexagon 2612.06762v1](https://hexagonmath.org/2612.06762v1) · [Zenodo v1.0](https://doi.org/10.5281/zenodo.25581730) |

Standalone proofs use separate Lake projects with pinned dependencies. Follow each project’s reproduction instructions. The historical counting batch reproduces against a pinned upstream Leaps in Bounds checkout.

- [C1484](covering-designs/C1484/README.md) (original [pinned package](https://github.com/edwares/math-proofs-lean/tree/3672812269d3599c38a43ef4f5851eb035008a88/C1484)) proves optimality of R. Belic’s 1997 construction. The lower bound was accepted in [Leaps in Bounds #705](https://github.com/daniel-munro/leaps-in-bounds/pull/705) on 23 December 2026 as author-attested Lean evidence, rather than independently verified by Leaps in Bounds. Eric Dwares directed the primarily AI-generated work using OpenAI ChatGPT and Codex. The proof builds on Rob Gardiner’s formalization and Daniel Munro’s statement library.

  Reproduce on Linux with Lean and Lake 4.36.0, Git, Bash and Python 3.11+:

  ```sh
  git clone https://github.com/edwares/math-proofs-lean.git
  cd math-proofs-lean
  git checkout 3672812269d3599c38a43ef4f5851eb035008a88
  cd C1484 && LEAPS=1 EXPORTS=0 bash verify.sh
  ```

- [C1794](covering-designs/C1794/README.md) includes a challenge file with one intentional placeholder for comparison. The proof builds independently of that file.
- [TripleCoverings](covering-designs/TripleCoverings/README.md) proves the full family in Lean and includes separate Python checks of the finite computations.

- [ThirtyBlocks](covering-designs/ThirtyBlocks/README.md) also proves C(2k−1,k,4) ≥ 29 for k ≥ 10 and ≥ 30 for k ≥ 16. The published supplement records successful local replay. It is outside the current Leaps in Bounds range; no submission is claimed. See [release provenance](covering-designs/ThirtyBlocks/RELEASE.md).

### Additional covering-design results

- [Counting](covering-designs/Counting/README.md): 38 previously known lower bounds, of which 25 matched upper witnesses at the historical checkpoint. Includes the 27 certificates from [#694](https://github.com/daniel-munro/leaps-in-bounds/pull/694) and C(15,8,4) ≥ 29 from [#712](https://github.com/daniel-munro/leaps-in-bounds/pull/712); the other ten are recorded separately.

## Reusable libraries

- [ResidualCapacity](libraries/ResidualCapacity/README.md): a reusable Lean library for recursive counting, two-catalogue exclusion and degree surplus, with [local replay evidence](libraries/ResidualCapacity/RELEASE.md).

## Organization and citations

New completed proofs belong in separate packages grouped by research area (for example, `extremal-combinatorics/zarankiewicz/` for future Zarankiewicz formalizations). This repository was formerly named `covering-numbers-lean`. Previously cited commits and branches remain intact. The [pre-reorganization main revision](https://github.com/edwares/math-proofs-lean/tree/824b89d5bd0f30a9def24c222de363b060215741) preserves the original paths. Use immutable commit links when citing proofs. Legacy top-level package README files point to the new locations and historical revisions.

Code is offered under the [MIT license](LICENSE), except content with its own explicit terms (such as the CC BY 4.0 Thirty Blocks supplement). The statement library from Leaps in Bounds retains its original copyright notice. The publications and data linked here have their own terms.
