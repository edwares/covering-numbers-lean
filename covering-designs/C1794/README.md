# The covering number C(17,9,4) is 28

Every family of nine-element subsets of seventeen points that covers all four-element subsets has at least 28 members, and a family with exactly 28 members exists. This settles the minimum for these parameters. It makes no assertion of priority.

[Challenge.lean](Challenge.lean) spells out both quantifiers in terms of finite sets, cardinalities and inclusion. It imports only Mathlib. [Solution.lean](Solution.lean) proves the identical statement, `covering_17_9_4`. Its lower bound applies to every covering. For the upper bound it exhibits a covering of size at most 28 and applies the lower bound to it. Using sets of blocks loses nothing for a minimum since deleting duplicate blocks preserves coverage.

## Reproduce

Use the pinned Lean 4.36.0 toolchain, Lake, Git, Python 3 and Bash on Linux. Start in this directory. Fetching the Mathlib cache is optional and saves substantial build time.

```sh
lake exe cache get
bash verify.sh
```

A plain `lake build` builds the solution. The verification script also compiles the challenge. The expected warning in the challenge concerns the intentional `sorry` used as a placeholder for comparison. The proof neither imports the challenge nor uses a placeholder. [Audit.lean](Audit.lean) checks that the solution and both bounds use only `propext`, `Classical.choice` and `Quot.sound`. The script compares the statement text and rechecks the exported proof and its dependencies with Lean's kernel. For two extra local checks with Nanoda and con-ron installed, run `EXTRA_CHECKS=1 bash verify.sh`.

These local checks are separate from the external Comparator run. The [Comparator configuration](comparator.json) selects one theorem with two conjuncts.

## Proof

1. **Force an unusually rigid link.** Suppose there were at most 27 blocks. Point and pair incidence counts force exactly 27. Choose a point of minimum degree and delete it from the 14 blocks through it. The resulting fourteen eight-sets cover the triples on sixteen points. A point's support is the set of rows containing it. At least eleven points must have supports shared by no other point.
2. **Find a fivefold pair.** Within this link, use row intersections and second moments to force a pair occurring together often. Six common rows are impossible. Seven common rows give equal supports. The equal-support analysis uses two kernel-checked finite tests. It proves that a link with at least eleven unique supports must have a pair occurring together in exactly five rows.
3. **Rule it out.** Those five common rows leave two rows private to each member of the pair. The overlap and cell counts force one private pair of rows to share four ordinary points. Complementary supports then impose a split into two sets of four and force an intersection of size at least six between rows. The link allows at most five. See [the final exclusion](LeapsInBounds/Proofs/C1794/Last.lean) and [the main proof](LeapsInBounds/Proofs/C1794.lean).
4. **Attain 28.** [Upper.lean](LeapsInBounds/Proofs/C1794/Upper.lean) verifies Rade Belic's 1997 construction. The proof relates bit masks to the actual blocks, checks sizes and checks coverage of all 2,380 quadruples.

## Sources and scope

The [preprint](https://hexagonmath.org/2612.05816v1) uses a bound of eight unique supports and gives a separate computational verification. The Lean proof suffices with at most ten. It proves the same exact covering number by excluding eleven directly. It does not certify the stronger eight-support bound, the general classification or the [supplement's programs](https://doi.org/10.5281/zenodo.25512514).

The source paper discusses [Gippini Requeijo's minimum-degree links](https://arxiv.org/abs/2610.31696v1), [Seleznow's classification](https://cairn-commons.com/claims/C-143) and [Zarco's discussion of fourteen-block triple coverings](https://github.com/alejandrozarco/covering-numbers/blob/d6cf2d3e3c14ebf85084872ccfca6d72ec070ecb/family/FAMILY.md). No result from these sources is assumed as an axiom. The upper construction comes from [the La Jolla Covering Repository](https://github.com/dmgordo/LJCR/blob/459bcaf247bd8d34610d946b0465864f7d4dfa37/coverings/coverdata.json#L42961-L42969).

The proof modules were developed for [Leaps in Bounds PR 679](https://github.com/daniel-munro/leaps-in-bounds/pull/679). This project reuses that development and Daniel Munro's [covering definitions](https://github.com/daniel-munro/leaps-in-bounds/blob/85d33939f3f76471a928050bd7bbcef44fa7804c/formal/LeapsInBounds/Statements/CoveringDesign.lean). It exposes a self-contained statement using standard finite sets. The solution imports the proof locally, so the PR's merge status has no bearing on the build.

Eric Dwares selected and directed the project. OpenAI ChatGPT and Codex developed the mathematical arguments, wrote the Lean files and verification scripts and prepared the documentation. An earlier AI-assisted audit of the informal proof informed parts of the argument. No human verification of the mathematical argument or proof is claimed. See [formalization.yaml](formalization.yaml) for the source relationships and scope. The code uses the [MIT license](../../LICENSE).
