# Residual capacity on a finite ground set

This standalone Lean 4.36.0 library proves a recursive counting bound for arbitrary finite covering problems. It supports repeated rows, unequal row sizes, obligations of different sizes, and local multiplicity bounds supplied by any separate argument. It also proves a group exclusion rule for two catalogs of missing sets, and a refinement using minimum degrees.

The only library dependency is Mathlib v4.36.0. The proofs do not import the 14-point project or any catalog. This is a formalization of counting arguments. No claim of mathematical priority is made.

## Main theorem

Let V be a finite set of marks and let the rows be indexed by a finite set I. Write Rᵤ for row u and t(S) for the number of row indices with S ⊆ Rᵤ. Equal rows at different indices count separately. Suppose

- d(S) ≤ t(S) for every subset S of V.
- c(S) bounds |Rᵤ ∖ S| whenever S ⊆ Rᵤ.

The first assumption is `Supported R d` and the second is `Fits R c`. Define d₀ = d and

$$
d_{q+1}(S)=\left\lceil
  \frac{\sum_{x\in V\setminus S} d_q(S\cup\{x\})}{c(S)}
\right\rceil.
$$

When c(S) = 0, the function returns zero. For valid inputs the numerator then vanishes. A positive numerator against zero capacity is itself a contradiction using `total_le_slots`.

For every q, `iterate_supported` proves d_q(S) ≤ t(S). The identity driving the induction is

$$
\sum_{x\in V\setminus S} t(S\cup\{x\}) =
\sum_{u:\,S\subseteq R_u}|R_u\setminus S|.
$$

Each side counts choices of one row through S and one further mark in the row. Taking S empty gives the incidence bound `iterated_bound`,

$$
\sum_{i\in V}d_q(\{i\})\;\le\;\sum_{u\in I}|R_u|.
$$

The separate theorem `row_bound` gives d_q(∅) ≤ |I|. If every row has size at most k then `slots_fit` supplies c(S) = max(0,k−|S|).

## Explicit point and pair formula

Let U be any family of obligations. If the rows cover U, the indicator that S is contained in some obligation is a supported starting demand. This is `shadow_supported`. For distinct i and j let s(i,j) count the distinct third marks z occurring with i and j in at least one obligation. With k ≥ 3 define

$$
D_i=\left\lceil
 \frac{\sum_{j\ne i}\lceil s(i,j)/(k-2)\rceil}{k-1}
\right\rceil.
$$

`demand_eq` identifies this expression with two iterations of the shadow bound. Theorem `residual_bound` gives ∑Dᵢ ≤ ∑|Rᵤ|. Hence `excluded` rules out a covering if ∑Dᵢ > k|I|. For three rows of size at most eight, 25 suffices for a contradiction. Any proof giving 27 is stronger than needed here.

## Uniform exclusion of a pair of catalogs

Let U contain all obligations left after the common rows. Each member X of the left catalog and Y of the right catalog is a **family of obligations still missed on that side**, contained in U. For each S let E(X,S) be the marks z outside S such that S ∪ {z} belongs to X. This is exact membership. Knowing only that an extension lies inside a larger missed set is insufficient for matching the same obligation across two mixed-size families.

Suppose l(S) ≤ |E(X,S)| for every left side and r(S) ≤ |E(Y,S)| for every right side. Then

$$
|E(X\cap Y,S)|\;\ge\;g(S)=\max(0,l(S)+r(S)-|E(U,S)|).
$$

The extra marks can vary with the particular pair. The same rounded starting demand ⌈g(S)/c(S)⌉ works for every pair. Theorem `two_link_excluded` says that if, after any number of steps, the point demands sum to more than bk, then no choice X,Y has a covering of X ∩ Y by at most b rows of size at most k.

## Degree surplus

Suppose uᵢ occurrences of i are already fixed and the final degree must be at least mᵢ. Let aᵢ ≤ uᵢ be any certified lower bound and Dᵢ any supported residual point demand. Then `surplus_bound` proves

$$
\sum_i m_i + \sum_i \max(0,a_i+D_i-m_i)
\;\le\; \sum_i u_i + \sum_{u\in I}|R_u|.
$$

The second sum counts compulsory incidences above the minimum. In the 14-point reduction, the twelve marks already have 6·6 + 14·7 = 134 incidences and need at least 12·13 = 156 in total. The three residual rows add at most 24, leaving at most two units of surplus. See `two_units` in the examples.

## Source map

| File | Contents |
|---|---|
| ResidualCapacity/Basic.lean | Exact extension identity, recursive bound, shadow, explicit formula and exclusion |
| ResidualCapacity/TwoLinks.lean | Group lower bounds, inclusion–exclusion and uniform contradiction |
| ResidualCapacity/Surplus.lean | Point-degree refinement and infeasibility test |
| ResidualCapacity.lean | Public imports |
| Examples.lean | Four checked examples |
| Audit.lean | Theorem signatures and standard axiom reports |

The examples prove C(6,4,3) ≥ 6, the twelve-mark threshold, the two-unit refinement and a case with nine catalog pairings. In the last example, each side misses two of three triple extensions of {0,1} and two of three extensions of {2,3}. Every pair of sides has at least one common missing extension through each pair. A single row of size three cannot contain both disjoint pairs. No one fixed extension is shared by all three members of the catalog.

## Build and audit

With the supplied Lean toolchain and a working Lake installation, run in this directory.

```sh
lake exe cache get
bash verify.sh
```

The default verification path runs Lake, checks the four examples, prints the theorem signatures and axioms, then runs LeanChecker separately on the three theorem modules and the examples. The top-level import file adds no theorems.

For an existing local Mathlib build, set `MATHLIB_LEAN_PATH` to the colon-separated Lean search path of Mathlib and its dependencies and run `bash verify.sh`. This path compiles the modules directly. The recorded run used the latter route with a clean copy of this package and the pinned Mathlib already available locally. The extra command `lake exe cache get` in a new checkout retrieves dependency artifacts. No network access, external prover or generated search transcript is needed once the dependencies are available.

The audit reports the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Kernel computation in the examples uses `decide +kernel`. The general proofs need no case search over a catalog.

## Additional full replay on 22 December 2026

After the per-module checks, the following command passed in Lean 4.36.0 on the same clean local compilation, with the package and pinned Mathlib dependencies on the Lean search path.

~~~sh
LEAN_NUM_THREADS=1 leanchecker --fresh --verbose ResidualCapacity
~~~

This replay starts from a fresh environment and checks the entire imported dependency tree of the library. It took 4 minutes 55 seconds locally. The transcript is in **evidence/fresh-verified.log**. The four examples are verified separately by **verify.sh**.

A different, optional invocation without the fresh flag tried to replay all modules under the same prefix concurrently and crashed with signal 11. Its cause is undetermined. The documented per-module checks and fresh replay passed. Dependency downloads from a new network environment have not been tested.
