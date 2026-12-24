# Computational supplement to Thirty blocks for quadruple coverings on 2k−1 points

The notation follows the manuscript. The two tests below address different deductions. The first examines local compatibility at 33 points. The second is an alternative computational argument for the octet step of the lower bound. It does not establish the necessity result in Section 7.

## Independent marked-link enumeration

The file `marked.py` starts with the eight affine incidence masks. Of all
3,432 masks of size seven, precisely 64 meet every pair of old masks.
Among these, the graph joining masks at intersection three has 135
eight-cliques. Checking triple intersection on each clique together with
the old octet leaves the original and fourteen alternatives. For every
survivor the position columns consist of seven complementary pairs.
Choosing the level zero containing the first row gives eight binary rows
closed under XOR. They constitute a three-dimensional binary vector space,
and the seven distinct nonzero coordinate functions realize every nonzero
linear form. All 91 pairs of alternatives violate the required pair bound
somewhere.

This recovers all links containing the chosen octet. At \(q=4\) there
are 43 weighted possibilities before additional symmetry reduction, one
unsplit and three positive splits for each of fourteen alternatives.
Marking every distinct support gives 512 cases.

| Marked size | Marked cases | Test |
|---|---:|---|
| 1 | 112 | Intrinsic matching and private pair counts |
| 2 | 112 | Intrinsic matching and private pair counts |
| 3 | 112 | Intrinsic matching and private pair counts |
| 4 | 176 | Fano lines, private pairs and pencils |

For the last row, the program finds a first pencil with the required
counts and no common private position for any triple across its lines.
For a second link it considers **all seven possible centers** of that
first pencil in its common plane. In every one of the 1,232 cases it finds
a line \(I\) with the required pair counts and two-element choices on
\(J,K\) satisfying every private triple test. Every possible common
relabeling takes a pencil to a pencil and every point matching within a
line is allowed. This covers arbitrary gluings without assuming a preferred
isomorphism. The last two numerical tests run through 625 ordered Case I
masks and 1,890 balanced multisets of four Case II traces.

## Audit of the independent integer search

### Reduction to a heavy support

A positive balanced inclusion-minimal subfamily is affinely independent.
If the signed columns had an affine dependence, changing the positive
weights in that direction until a coefficient vanished would keep all
marginals and the total fixed. Each column has coordinate sum zero, so
the family has size \(M\le14\). Pair intersections are at least three.
Indeed triple intersection requires the intersection of two members to
meet a random support in at least one position. Its mean is half the
intersection size, and size two would give strict excess on either member.

The matrix of pair intersections minus three is nonnegative, with weighted
row sums \(1/2\). If all weights are less than \(1/12\), unweighted row
sums are at least seven. Their weighted mean is \(M/2\), forcing equality
and \(M=14\). The fourteen ordinary position counts have sum 98 and sum
of squares 686, hence are all seven.

At each member, the thirteen traces on its positions are pairwise
intersecting and have degrees six. Total size 42 forces at most three
traces larger than triples and at least one. The standalone program
enumerates each distinct triple system first, then all positive
multiplicities up to twelve total triples, then every nondecreasing list
of larger traces meeting those triples and filling the residual degrees.
For one remaining trace its mask is forced. Larger traces automatically
meet one another. The 389 completed multisets all have at least three
equal pairs of triples and at most three containments of a triple in a
larger trace, with multiplicity. This number of completions need not
equal the manuscript's 38, which uses a different symmetry reduction.
An equal pair at one member gives two containments at its two partners,
since two four-sets on the seven outside positions meet. The center and
partners can be recovered from a containment, so the total count is
impossible. Some support therefore has weight \(p\ge1/12\).

### What the integer inequalities mean

Index the anchor's seven positions first. For a nonanchor support encode
a bit \(z_j\) by membership in the first half and **nonmembership** in the
second half. The coded anchor has all bits one. Every coded bit has mean
one half before removing the anchor. The program uses

\[
A_0(z)=11z_0-5,\qquad A_j(z)=z_j-z_0\quad(1\le j<m),
\]

with \(m=7\) for first-half tests and \(m=13\) thereafter. In the second
case the final bit can be dropped because the two halves have equal
coded sizes. In either case a genuine balanced family must satisfy

\[
\sum_{x\ne a} w_x A(x)+(p-1/12)A(a)=0.
\]

For the first coordinate the nonanchor total is
\(11(1/2-p)-5(1-p)=1/2-6p\) and the anchor coordinate is six.
For each difference coordinate the total is zero. A separating functional
that is nonnegative on all offered columns including the anchor and
positive on one required nonanchor column is thus decisive. Its validity
does not require trusting the simplex pivot rule. The program checks every
such sign directly. Failure to find a functional only selects a branch or
leaves a case to be examined further.

The instrumented replay lifts a computed functional \(c\) to fourteen
ordinary signed coordinates. Take
\(h_0=11c_0-\sum_{j>0}c_j\), take \(h_j=c_j\) on the remaining first-half
coordinates and \(h_j=-c_j\) on second-half coordinates, padding missing
coefficients with zero. For ordinary signed support and anchor vectors
\(v,a\) it checks \(h\cdot(11v+a)=22 c\cdot A(v)\) and all required signs.
The notation \(A(v)\) here includes the omitted-bit encoding.
The replay tested 10,838 separating witnesses in 3,128,552 evaluations.

### Search completeness

1. Every intersecting set of triples is reached by adjoining its masks
   in increasing order. A new orbit marks all 5,040 permutations, and a
   previously marked node still has its descendants visited. Direct visits
   and the size of the union of marked images both equal 1,278,686.
   There are 604 orbits. An empty triple set is impossible since every
   trace would then have size at least four, above the mean \(7/2\).
   The two surviving first-half types are six or seven Fano lines.
   For six lines the program separately requires each possible larger
   trace to test feasibility. Exactly four survive, each the missing line
   plus one point. For seven lines 56 larger traces remain available.

2. Choose one representative of each distinct triple trace. Its other
   half omits three points. Testing pairs and all triples against earlier
   representatives checks precisely the required local intersection
   conditions. A permutation can order second-half labels by their
   complete membership histories, ones before zeros at the first differing
   row. At every prefix this makes each new selection an initial segment
   in any group of identical histories. Thus the prefix rule loses no
   orbit. At completion the sorted seven histories determine all rows up
   to a second-half permutation. The seven base-128 digits fit in 49 bits.
   The program marks only images under first-half permutations preserving
   the line set. Every skipped seed has a processed equivalent.

3. In any purported counterexample choose representatives minimizing
   \(\sum_{i<j}|d_i\cap d_j|\), where the \(d_i\) are the omitted triples.
   This integer is invariant under both relabelings. A further support
   on an existing line cannot replace its representative with a strictly
   smaller score. The computed change includes the coded anchor, whose
   contribution cancels because both omitted triples have size three.
   All ties are retained. A candidate must still meet every fixed pair
   and satisfy the pair counts. The minimization rule is applied only to
   the original representatives.

4. At a split the included child keeps every remaining support consistent
   with the enlarged fixed set. The excluded child loses only the selected
   support. The limit of fourteen applies to a minimal balanced subfamily.
   The program never assumes that an optional pool is mutually compatible.
   If an integer exclusion fails and no split is available, the program
   aborts, so this cannot silently become a success.

5. A direct leaf actually contains eight members meeting pairwise in
   three positions. The extra replay checks the complementary position
   pairs and binary linear code directly. There are two direct leaves,
   one at a root of size eight and one at a node of size eleven.
   These counts refer to the search tree, not to two affine isomorphism types.

| Distinct lines | Sorted assignments | Seed orbits | Splits | Integer exclusions | Direct leaves |
|---|---:|---:|---:|---:|---:|
| 6 | 56,369 | 2,764 | 352 | 3,116 | 0 |
| 7 | 891,753 | 6,392 | 678 | 7,068 | 2 |

Each row satisfies leaves minus splits equals seed orbits. The seven-line
count includes the one already affine seed orbit. The normal program
reproduced the supplied log byte for byte under GCC undefined-behavior
sanitization and standard-library assertions. Its largest reported
absolute separating coefficient was 768. Results remain computer-assisted
and rely on the elementary reductions and on correct execution of this code.

## Replay

Place `standalone.cpp` alongside the two Python files, or change the source
path below to its actual location. Use Python 3.10 or later without
optimization and a GCC compiler with C++17 support.

```sh
python3 marked.py
g++ -std=c++17 -O2 -Wall -Wextra -D_GLIBCXX_ASSERTIONS \
    -fsanitize=undefined -fno-sanitize-recover=all standalone.cpp -o standalone
./standalone
python3 replay_extra.py standalone.cpp > extra.cpp
g++ -std=c++17 -O3 -Wall -Wextra -D_GLIBCXX_ASSERTIONS -ftrapv extra.cpp -o extra
./extra
```

The instrumented program is a modified replay of the same search.
The marked-link enumeration is separate and reads no search output.
Neither calculation requires any previously supplied witness file.
