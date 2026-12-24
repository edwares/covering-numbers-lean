# The covering number C(14,8,4) is 24

A covering consists of eight-element subsets, called blocks, of a fixed set of fourteen points. Every four-element subset of the point set must lie in some block. **Every covering has at least 24 blocks, and a covering with exactly 24 blocks exists.** This proves that R. Belic’s 1997 construction is optimal.

[Challenge.lean](Challenge.lean) states both claims in one theorem, `covering_14_8_4`. It uses only finite sets, cardinalities and inclusion over Mathlib. The labels are the numbers 0 through 13. A set of blocks suffices even if repeated blocks are allowed, as in the paper. Removing duplicates preserves every covered quadruple and never increases the size. Conversely, a covering without repeats also qualifies when repeats are allowed.

[Solution.lean](Solution.lean) proves the same statement using [Exact.lean](Exact.lean). The placeholder in the Challenge is intentional and the proof is independent of that file. [comparator.json](comparator.json) selects this single theorem and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Why the last block matters

[Dai, Li and Toulouse, Table 3](https://combinatorialpress.com/article/jcmcc/Volume%20068/vol-068-paper%203.pdf#page=25), reported the interval 23 to 24 in 2009. This project formalizes [Theorem 1 of Eric Dwares’s paper](https://hexagonmath.org/2612.05802v1). A standard point count already gives 23. Every point must lie in at least 13 blocks, since deleting it from its blocks leaves a triple covering on thirteen points. Thus there are at least 182 point incidences. Twenty-three blocks supply 184, leaving two incidences above the minimum. The proof uses this narrow margin to force the structure of a hypothetical 23-block covering.

For researchers in covering designs, this determines an exact table entry and gives a lower bound usable in larger designs by taking links. The computational issue is to rule out every way of aligning two links on the same twelve remaining points. The formal proof checks that the search retains all necessary cases. It makes no claim of priority or uniqueness of the optimum.

## Proof map

1. **Find two points.** [Thirteen](C1484/Thirteen.lean) establishes the required thirteen-point lower bound. [Pivot](C1484/Pivot.lean) uses it and the [twelve-point bound](C1484/Twelve.lean) to obtain two points of degree 13 meeting in precisely six blocks. The latter bound rules out the exceptional case where the two higher-degree points always occur together.
2. **Separate the rows.** Removing the chosen points gives six common rows of size six, two groups of seven rows of size seven, and three remaining blocks of size eight. The six common rows together with the seven rows of either group must cover every triple on the remaining points. [The reduction](C1484.lean) normalizes the six common rows into one of seven classes and extracts the two groups.
3. **Cover every possible group.** For one group, each point belongs to at least three of the seven rows. [SevenMulti](C1484/SevenMulti.lean) excludes two or more points of degree three in this group. If none has degree three, the 49 incidences force one degree five and eleven degrees four. Each of these two profiles has 17 possible exceptional-point positions across the seven classes after symmetry reduction. [SevenCombine](C1484/SevenCombine.lean) and [Exact](Exact.lean) use all 34 sequences of checked transitions. [ENUMERATION.md](ENUMERATION.md) explains the search invariant.
4. **Keep the two sides aligned.** A point permutation that places the first group in the representative list must move the other group by the same permutation. The seven rows of each group may be reordered separately. [SevenTransport](C1484/SevenTransport.lean) and [SevenClosure](C1484/SevenClosure.lean) justify using a representative list for the first side and the full labelled list for the second.
5. **Count the missing incidences.** For a pair of points, count the distinct third points that occur with that pair in a missed quadruple. Each further block through the pair supplies at most six of them. Summing the resulting rounded-up lower bounds over partners and dividing by seven, again rounding up, bounds the required occurrences of each point. [SevenPackedAll](C1484/SevenPackedAll.lean) checks that total demand is at least 27 across the 2,571,495 indexed pairings. [ResidualDemand](C1484/ResidualDemand.lean) shows that three eight-sets can supply only 24.
6. **Attain the minimum.** [Upper](C1484/Upper.lean) verifies Belic’s blocks and their coverage of all 1,001 quadruples. [upper.txt](upper.txt) gives the blocks with labels 1 through 14.

## Sources and scope

The proof follows the two-link argument in Dwares’s paper. That paper discusses Gippini Requeijo’s minimum-degree links and Dwares’s earlier two-link argument for C(16,7,3). It cites Gordon, Kuperberg and Patashnik for the known value C(13,7,3) = 13. Here Lean proves the lower bound it needs. For C(12,6,3) it uses the lower bound of [Gordon, Patashnik, Petro and Taylor, Theorem 4.4](https://combinatorialpress.com/ars-articles/volume-040-ars-articles/minimum-12-6-3-covers/). The paper also supplies an alternative appendix argument for that exceptional case, which is outside this formalization.

The [computational supplement](https://doi.org/10.5281/zenodo.25510313) gives a separate enumeration. Python and C++ helped generate inputs to Lean’s tests. No correctness claim about those programs or the supplement is needed. The certificates establish sufficient coverage and the obstruction for every required pairing. The theorem makes no separate claim about exact orbit counts, duplicate-free lists or the number of pairings with equality at 27.

The construction is due to R. Belic, 25 April 1997, in [D. M. Gordon’s La Jolla Coverings Repository, v1.2.1](https://doi.org/10.5281/zenodo.24119701). [formalization.yaml](formalization.yaml) gives the bibliography, prior formalizations and automation disclosure.

## Checking the Leaps in Bounds certificate

[The lower-bound theorem](LeapsInBounds/Proofs/C1484.lean), `C1484.leaps_lower24`, has the two covering hypotheses grouped into one conjunction. Its type unfolds to the same proposition as `LeapsInBounds.CoveringDesign.LowerBound 14 8 4 24`. An `Iff.rfl` example checks the match. The proof applies the first half of `covering_14_8_4` to the two projections of the conjunction.

From this directory, run

```sh
LEAPS=1 EXPORTS=0 bash verify.sh
```

This builds the proof from source, checks the two audits, replays the final `Exact` and `Solution` modules over their compiled imports, and runs the [upstream checker](https://github.com/daniel-munro/leaps-in-bounds/blob/14e8c25cb9b6b4b2600d0d7e2f0927f4baa4d52d/scripts/check_lean.lean) on [the certificate request](leaps.json). [check_leaps.py](check_leaps.py) fetches that fixed revision and requires byte-for-byte matches for the statement file and toolchain. To use a local clone containing that commit instead, set `LEAPS` to its absolute path.

The upstream checker replays declarations under `LeapsInBounds.Proofs`, checks the type against the trusted declaration and walks the transitive dependencies for disallowed axioms. The other modules are checked by Lean when building from source. This command skips the separate whole-export checks described below. The one placeholder in [Challenge.lean](Challenge.lean) is outside both proof graphs.

## Reproducing the proof

Use Linux, Lean and Lake 4.36.0, Git, Bash and Python 3.11 or later. The full Comparator run also needs Bubblewrap (`bwrap`) with permission to create Linux namespaces, and con-ron for the independent replay. Start in this directory. The generated sources are large. Allow several gigabytes for dependencies and temporary output and substantial time for kernel computation. A parallel build may start several expensive tests at once.

For quick source checks and an independent enumeration of all quadruples, run

```sh
python3 preflight.py
python3 witness-check.py
```

To fetch the required Mathlib cache, build local modules one at a time, check both audits, export the compared declarations and run Lake Comparator and con-ron locally, use

```sh
bash verify.sh
```

The serial build writes fresh temporary local modules and removes them on exit. `EXPORTS=0` skips exports. With `EXPORTS=kernel`, Lean’s `leanchecker --from-export` replays the Solution export directly, skipping Comparator and con-ron. `GET_CACHE=0` skips cache retrieval if dependencies are already installed. `BUILD=lake` uses a resumable Lake build, which can run multiple jobs even with one Lean thread. Set `CON_RON` to an executable path to select a specific independent checker. The registry chooses its own checker versions and verification environment. If Bubblewrap cannot create its sandbox, the full Comparator command fails even after a successful statement comparison. Use a Linux environment that supports the sandbox for the complete run.

With the dependencies installed, the ordinary project targets are

```sh
lake build Challenge Solution LeapsInBounds.Proofs.C1484
lake env lean Audit.lean
lake env lean AuditCatalog.lean
```

A default `lake build` builds the Solution. [Audit.lean](Audit.lean) checks the axiom sets of the theorem and its bounds. [AuditCatalog.lean](AuditCatalog.lean) checks search and transition lemmas. The local script compares exports made in the same environment. A registry run additionally verifies the provenance of the Challenge’s dependency closure and performs its own isolated checks.

## Code and authorship

Eric Dwares selected and directed the project. OpenAI ChatGPT and Codex developed the mathematical arguments, generated and tested certificate data, wrote the new Lean proofs, adapted existing modules and prepared the documentation. No independent human review of the formalization is claimed.

The [40 listed modules](gardiner-modules.txt) are a port of Rob Gardiner’s [Covering designs, v2.0.0](https://github.com/renidrag/covering/tree/26628d5f9a21b4262aa6b540163e37c87041d97f/lean/CoveringDesigns). The port changes module visibility and metaprogram imports. It uses his proof of `CoveringDesigns.GPPTStructural.lower_bound_fifteen` and adapts his axiom-audit approach. The [Leaps in Bounds statement library](https://github.com/daniel-munro/leaps-in-bounds/blob/14e8c25cb9b6b4b2600d0d7e2f0927f4baa4d52d/formal/LeapsInBounds/Statements/CoveringDesign.lean) by Daniel Munro is unchanged. Code is distributed under the [MIT license](LICENSE).
