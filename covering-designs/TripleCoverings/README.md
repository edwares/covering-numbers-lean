# Triple coverings of a set of size 2k−1

The minimum number of blocks of size $k$ needed to cover every triple of a set of size $2k-1$ is

| Block size | Minimum number of blocks |
|---|---:|
| $7 \le k \le 9$ | 13 |
| $k \ge 10$ | 14 |

[Family.lean](TripleCover/Family.lean) proves `TripleCover.covering_triples`. The first part of the statement bounds the size of every covering family. The second part produces a family attaining that bound. Both clauses use only finite sets, cardinalities and inclusion. The same file specializes the theorem to each of $k=7,\ldots,14$.

## Verify the result

Start in `covering-designs/TripleCoverings/` with Git, Bash and [elan](https://github.com/leanprover/elan) on Linux. The toolchain is Lean 4.36.0. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. Fetching the Mathlib cache saves compilation time.

```sh
lake exe cache get
bash verify.sh --replay
```

A plain `lake build` compiles the library. [verify.sh](verify.sh) also prints the definitions and theorem dependencies in [Results.lean](Results.lean). [Audit.lean](Audit.lean) checks the theorem against a separate statement of its type and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound` across all visible declarations in the proof modules. The optional `--replay` flag runs the toolchain’s `leanchecker` separately on each of the 40 proof modules.

[Independent.lean](Independent.lean) checks five further statements under the same axiom restriction.

- The minimum is the least attainable size on **any** finite ground set of the required cardinality.
- The bound on low points holds when coverage is stated using three-element sets.
- At $k=9$ a thirteen-row covering with exactly two low points exists.
- In every such covering those two points have degree six and all other points have degree seven.
- At $k=6$ a thirteen-row covering with four low points shows why the restriction starts at seven.

## Why the minimum changes at ten

The proof writes $m=k-1$. A row is a block position. Allowing two rows to hold the same block makes it possible to extend a shorter covering by repeating a row. [Exact.lean](TripleCover/Exact.lean) converts the result back to families of distinct sets.

1. [Count incidences](TripleCover/Counting.lean). Every pair occurs in at least three rows. Every point occurs in at least six. Call a point low if it occurs in exactly six rows. In a thirteen-row covering with $\ell$ low points, $13k \ge 7(2k-1)-\ell$, so $\ell \ge k-7$.
2. [Exclude three low points](TripleCover/Family.lean). The three marked points must occur together in one, two or three rows. [Projection.lean](TripleCover/Projection.lean) restricts the incidence patterns of the remaining points. [Three.lean](TripleCover/Three.lean) excludes three shared rows. For one and two shared rows, Lean checks finite case splits and row inequalities, ending in the [one-row](TripleCover/One.lean) and [two-row](TripleCover/Two.lean) arguments. The theorem `at_most_two_low` applies to every $k \ge 7$.
3. [Deduce the lower bounds](TripleCover/Lower.lean). At $k \ge 10$ the count forces at least three low points, ruling out thirteen rows. At smaller block sizes in the theorem, a hypothetical twelve-row covering would yield a thirteen-row covering with at least four low points by duplicating a suitable row. [Tail15.lean](TripleCover/Tail15.lean) gives a separate counting proof of the lower bound for $k \ge 15$.
4. [Attain the bounds](TripleCover/Upper.lean). Lean verifies three thirteen-block examples and four starting examples for fourteen blocks. For the latter, a repeatable extension adds eight points and raises the block size by four.

## Reproduce the finite work

The Lean proof uses the checked-in Lean modules. It needs no Python interpreter, solver or external certificate files. For a separate calculation, the [Python checks](verification/README.md) enumerate maximal cliques, test linear inequalities and check the constructions. With Python 3.10 or later and assertions enabled, run the following from this directory.

```sh
python3 -B verification/verify.py
python3 -B verification/demand.py
python3 -B verification/geometry_audit.py
python3 -B verification/constructions.py
bash generators/regenerate.sh
```

The last command regenerates 17 Lean modules under `generators/generated/` and compares them byte for byte with the proof sources. The [GitHub workflow](../../.github/workflows/triple-coverings.yml) runs the Lean and Python checks in separate jobs.

## Sources and scope

The [La Jolla archive of 10 November 2026](https://doi.org/10.5281/zenodo.24119701) lists bounds of 13 and 14 for $10 \le k \le 14$. The theorem gives equality at 14 in all five cases. [Nosov, Sachkov and Tarakanov (1983, p. 131)](https://www.mathnet.ru/php/getFT.phtml?jrnid=intv&option_lang=eng&paperid=57&what=fullt#page=12) credit [Todorov and Tonchev (1982), reference 232](https://www.mathnet.ru/php/getFT.phtml?jrnid=intv&option_lang=eng&paperid=57&what=fullt#page=58) with the value 14 for $k \ge 15$. See also [Gordon and Stinson, Table 1.35](https://dmgordon.org/papers/hcd.pdf#page=5), and the [construction credits](verification/README.md#witness-attribution). The historical comparisons are separate from the formal result. No priority claim is made.

Eric Dwares selected and directed this project. OpenAI ChatGPT and Codex developed the mathematical arguments and prepared the Lean proofs, scripts and documentation. No independent human verification is claimed. The [MIT license](../../LICENSE) covers the code. Third-party data retain their source terms.
