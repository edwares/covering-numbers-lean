# Covering designs in Lean · 38 lower bounds

This is a local checkpoint for the Leaps in Bounds catalog at [85d3393](https://github.com/daniel-munro/leaps-in-bounds/tree/85d33939f3f76471a928050bd7bbcef44fa7804c), prepared on December 22, 2026. The tally counts Lean evidence for values in that snapshot. All 38 lower endpoints already appeared there. There are 17 direct proofs and 21 point-deletion consequences. Existing constructions match 25 of these lower bounds.

## Review status

| Patch | Lower bounds | Equal to existing upper | Status at preparation |
|---|---:|---:|---|
| 01-counting | 27 | 20 | The original proof batch in [PR #694](https://github.com/daniel-munro/leaps-in-bounds/pull/694) |
| 02-ten | 4 | 2 | Local, depends on 01 |
| 03-seven-more | 7 | 3 | Local, depends on 01, can be applied independently of 02 |

Inspect the notes on stronger results below before selecting certificates for submission. Dates in the draft YAML files reflect the preparation date. No verifier manifest is included. The repository's trusted verifier must handle that.

## The seven additions

| Parameters | Lean lower | Snapshot upper | Reason |
|---|---:|---:|---|
| C(12,6,3) | 15 | 15 | Compare repeated columns and proper containments |
| C(14,7,3) | 15 | 15 | The same seven-row argument |
| C(13,7,3) | 13 | 13 | Normalize three columns and exclude six cases |
| C(13,7,4) | 28 | 30 | Lift C(12,6,3) |
| C(14,8,5) | 49 | 55 | Lift the preceding row |
| C(14,8,4) | 23 | 24 | Lift C(13,7,3) |
| C(15,8,4) | 29 | 30 | Lift C(14,7,3) |

**Where the snapshot is behind the literature.** Rob Gardiner's [Lean project](https://github.com/renidrag/covering/tree/main/coverings/13-7-4) establishes C(13,7,4) = 30. This implies C(14,8,5) ≥ 53 by point deletion. Prefer those stronger results for a future contribution if the proofs can be integrated and attributed. Eric Dwares's computational preprints give [C(14,8,4) = 24](https://hexagonmath.org/2612.05802v1) and [C(15,8,4) = 30](https://hexagonmath.org/2612.05838v1). The proofs in this archive reach 23 and 29, respectively. Other gaps should also be checked against current literature before submitting. The file checks/FromLiterature.lean states conditional implications, with all external assumptions visible. None is included in the total of 38.

## Why the direct proofs work

In a proposed fourteen-block covering with v = 2k and k equal to six or seven, every point lies in exactly seven blocks. Fix one point as the center. Each other point gives a column listing the rows in which it appears. Every two columns intersect. Call a column light if its size is three. In each link count ordered pairs of distinct labels with equal light columns. Also count the pairs where a light column is properly contained in another. A checked decision tree and the row totals imply that the first count is larger. But changing the center takes each equality to a proper containment. Summation over centers gives a contradiction.

For (13,7,3), twelve blocks force seven points of degree six and six of degree seven. Some two points of degree seven share three, five or six blocks. Mark one point of degree six. The sizes of the eight regions of the three columns give six cases up to row permutation. The six other short columns must meet each marked column and each other in three rows. A checked search rules out even five of these columns in each case.

The earlier ten-point proof normalizes two incident links, uses 17 representatives for the first, and checks 1,302 possibilities for the second. A mask calculation excludes completion by three more blocks. That proof uses the C(9,4,2) result of 01. All three batches use the repository's point-deletion theorem from [PR #621](https://github.com/daniel-munro/leaps-in-bounds/pull/621).

## Reproduction

Use a clean checkout at the revision above, its Python dependencies and the specified Lean toolchain (v4.36.0). Set BUNDLE to the absolute path to the extracted archive. Run from the repository root. The single combined patch and the three sequential patches give the same source tree.

```sh
git apply --check "$BUNDLE/covering-38.patch"
git apply "$BUNDLE/covering-38.patch"
python scripts/check_notes.py
python scripts/check_certificates.py --allow-pending --new $(cat "$BUNDLE/checks/Allyml.txt")
sh scripts/build.sh check
python "$BUNDLE/verify_cases.py"
python "$BUNDLE/check_seven.py"
python scripts/verify_certificates.py --base HEAD --dry-run -v $(cat "$BUNDLE/checks/Allids.txt")
(cd formal && lake env lean "$BUNDLE/checks/AllAudit.lean")
```

To review only the additions to 01, use the patches in split/ instead of the combined patch. For just the seven newest results use 01 and 03 and the Moreids, Moreyml and MoreAudit files. The catalog comparison in verify_cases.py expects the entire batch. The case generators are optional. generate_tree.py prints the decision-tree section in CoveringDesignSeven/Cases.lean, from theorem join through theorem checked. regenerate_tables.py reproduces the tables for the ten-point proof. check_ten.py independently checks the ten-point finite search.

## Evidence and limits

- The unmodified repository verifier ran in three batches. Logs verify31, verifyseven and verifythirteen record 62/62, 10/10 and 4/4 certificate checks including the existing constructions. The first attempt to replay the last two proofs exited without a diagnostic. Repeating in isolation with LEAN_NUM_THREADS=1 and a 64 MiB shell stack passed. The cause of the first exit is unknown.
- The combined theorem type and axiom audit checks 38 results. Only propext, Classical.choice and Quot.sound occur. The separate site checks ran on the original 31 and on 01 plus 03. The site reports two pre-existing blocked-list warnings for covering codes. All verification runs used dry-run mode.
- The fresh combined patch application was checked against the split files. The 38-case independent test compares the catalog values, checks all lift arithmetic and enumerates every covered subset of each upper witness. check_seven.py also tests the seven-row counts and the six clique exclusions independently.
- results.csv contains the 38 endpoints and certificate IDs. next-targets.csv groups the other 35 lower endpoints of this snapshot into 21 chains. A starting entry in this table is a proof task for this batch. Some already have proofs elsewhere. Conditional.lean checks only the implications within those chains. No priority claim is made.
