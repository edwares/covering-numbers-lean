# Enumerating the seven new rows

The verification has two layers. The first defines a mathematical catalog by executable Lean recursion and proves both directions of its specification. The second checks more efficient certificates of coverage, using many bits of a natural number at once. The second layer avoids evaluating the first recursion on hundreds of millions of partial assignments.

## The specification and its search

A side assigns each of the twelve points a subset of the seven row indices. The point labels stay fixed during the search. The predicate `Admissible A X` includes row width seven, triple coverage together with the common rows A, minimum column degree three, and the equality rule for a column of degree three.

The theorem `C1484.Seven.catalog_iff` states

```lean
Admissible (rep k) X ↔ ∃ σ : RowRen, permSide σ X ∈ catalog k
```

The row permutation acts on every column by the same bijection of the seven indices. Rows may be equal. Permuting them preserves both admissibility and the missed quadruples when the side is paired with any other side.

- **SevenRows.lean** proves row invariance and the legitimacy of prefix ordering. When two rows agree on all assigned points, placing the next one in the lower-indexed row keeps a representative. Among permutations fixing the assigned columns, minimize the sum of row indices in the new support. A reversed tie could be swapped to lower that sum.
- **SevenStep.lean** verifies incremental checks. The current row lengths must allow completion to seven, and every triple on the assigned points must be covered. When assigning v, only triples containing v require a new test.
- **SevenSearch.lean** proves that there are 49 side incidences. It guesses the degree-three set D, tries those columns first and reserves at least four incidences for every unassigned point outside D. Its soundness induction maintains the width and triple conditions. Its completeness induction keeps a row permutation matching the assigned prefix after every step.
- **SevenCatalog.lean** checks seven specific point orders, puts the members of D first, runs the search over every D, and proves the specification. It also proves that excluding every pair of catalog entries is equivalent to excluding every admissible pair.

## Why the packed check suffices

A board stores one partial assignment at each live bit position. Its field `C i r` stores a bit for membership of row r in the support at point i. The width n and active mask select live lanes. Inactive entries can be arbitrary.

For a fixed set P of assigned points, the invariant `Packed.Contains A D P B` says that every admissible side with degree-three set D matches some live lane of board B on P, after one common permutation of the seven rows. It requires neither uniqueness nor a proof that every partial assignment extends to a side. The initial board has a single live lane and P is empty.

The `SevenViable*` modules prove that a valid extension always passes the bit tests for row capacities, prefix ordering, incidence budget, pair multiplicity and triple coverage. For every possible next support c, `SevenBoard.lean` tests whether each live lane passing these tests has a successor on the next board. An offset with components a and b proposes the successor position j + a − b for a parent at position j. The corresponding shifts are checked one bit at a time in the soundness proof. The test verifies that the target position is live, preserves every old membership bit and assigns exactly c to the new point.

`SevenBoardProof.lean` combines the two directions needed for completeness. A genuine side can be ordered to pass the tests, and a zero transition failure mask guarantees a matching successor. Induction over twelve labels suffices. Extra lanes and duplicate successors are harmless.

## The two degree profiles

The separate low-pair argument excludes sides with at least two degree-three points. A side with exactly one low point lies in an S branch. If there is no low point, the 49 incidences force eleven columns of degree four and one column of degree five. This is an H branch. The exceptional point can be moved to a representative under point permutations that preserve the common core. The two endpoint sides must eventually undergo the same point relabeling.

The `SevenHighBudget*` modules add a pruning rule for the H branches. For each already assigned point i of degree d, the intersection sizes of its column with all columns, including itself, sum to 7d. Every unassigned point j of degree e must contribute at least the larger of d + e − 7 and three minus the common-row overlap. If the known contributions and these reserves exceed 7d, the partial assignment has no completion. `SevenBoardHigh.lean` proves the transition invariant for this profile.

## Reading the generated modules

In names such as `SevenS6L0Done.lean`, 6 is the one-based paper class and 0 is the zero-based exceptional point. `Layer12` defines the final board. The matching `Done` file supplies the preceding boards, offsets and checked transitions. A terminal board may have no live lanes. This rules out the profile for that representative. A nonempty board requires a separate check moving every live lane into the first-side list.

Layer sizes, a chosen point order and the offset lists are certificate data. Correctness requires the proved transition tests. A printed catalog count or successful external run cannot replace those checks. The full proof also requires covering all exceptional-point representatives, transporting the second side using the same point permutation and excluding the resulting pairs.

## Reproduction details

The 34 final boards and 34 corresponding transition files contain the certificate data. Lean checks those sources directly without running a generator. Synchronous elaboration in the larger modules reduces peak memory. The `SevenSlices` proof allows a long list of candidate supports to be checked in smaller chunks, including the entire final remainder. The `SevenFast*` and `SevenQuickBoard` modules use a four-entry Boolean circuit when the H branch assigns a four-element support. The new circuit has its own soundness proof and shares the same transition invariant.

To audit the generic contracts and axiom sets after the modules have been built, run

    lake env lean AuditCatalog.lean
