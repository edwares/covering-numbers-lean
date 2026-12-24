module

public import ResidualCapacity.TwoLinks

/-!
# Degree surplus

Rows already chosen contribute a fixed number of incidences. A minimum
total degree at each point forces a further constraint on a completion.
-/
@[expose] public section
open Finset
namespace ResidualCapacity

variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
    {R : I → Finset V} {d : Finset V → ℕ}

/-- Each point has a known lower bound on completed degree and on the
number of occurrences already chosen. Neither bound has to be tight. -/
theorem surplus_bound (supported : Supported R d) (minimum used lower : V → ℕ)
    (minDegree : ∀ i, minimum i ≤ used i + (through R {i}).card)
    (known : ∀ i, lower i ≤ used i) :
    (∑ i, minimum i) + (∑ i, (lower i + d {i} - minimum i)) ≤
      (∑ i, used i) + ∑ u, (R u).card := by
  have own : Supported R (fun S => (through R S).card) := fun _ => le_rfl
  apply le_trans _ (Nat.add_le_add_left (incidence_bound own) (∑ i, used i))
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have a := minDegree i
  have b := known i
  have h := supported {i}
  omega

/-- This version has a pointwise lower bound and only a total budget for
the previously chosen rows. The same bound can serve a whole group. -/
theorem surplus_excluded {k b n : ℕ} {c : Finset V → ℕ}
    (cap : Fits R c) (supported : Supported R d)
    (minimum used lower : V → ℕ) (known : ∀ i, lower i ≤ used i)
    (budget : ∑ i, used i ≤ b) (width : ∀ u, (R u).card ≤ k)
    (large : b + Fintype.card I * k <
      (∑ i, minimum i) + (∑ i, (lower i + iterate c d n {i} - minimum i))) :
    ¬ ∀ i, minimum i ≤ used i + (through R {i}).card := by
  intro minDegree
  have cost := surplus_bound (iterate_supported cap supported n) minimum used lower minDegree known
  have slots : (∑ u, (R u).card) ≤ Fintype.card I * k := by
    calc
      _ ≤ ∑ _ : I, k := sum_le_sum fun u _ => width u
      _ = _ := by simp
  exact (not_le.mpr large) (cost.trans (Nat.add_le_add budget slots))

end ResidualCapacity
