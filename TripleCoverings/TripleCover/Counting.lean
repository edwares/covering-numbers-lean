module

public import TripleCover.Basic

@[expose] public section

/-! Section 1. Double counting over arbitrary sets of row indices and points. -/
namespace TripleCover
open Finset
variable {m b : ℕ} {B : Rows m b}

/-- Each incidence in the specified rectangle contributes once to either sum. -/
theorem countOn (B : Rows m b) (R : Finset (Fin b)) (X : Finset (Pt m)) :
    (∑ x ∈ X, (R ∩ support B x).card) = ∑ i ∈ R, (B i ∩ X).card := by
  simp only [support, inter_filter, inter_univ, card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← card_filter, filter_mem_eq_inter, inter_comm]

/-- If every row of R contains S, it supplies exactly m+1-|S| other points. -/
theorem countOutside (hB : IsCover B) {R : Finset (Fin b)} {S : Finset (Pt m)}
    (h : ∀ i ∈ R, S ⊆ B i) :
    (∑ x ∈ univ \ S, (R ∩ support B x).card) = R.card * (m + 1 - S.card) := by
  rw [countOn]
  have step : ∀ i ∈ R, (B i ∩ (univ \ S)).card = m + 1 - S.card := by
    intro i hi
    rw [← inter_sdiff_assoc, inter_univ, card_sdiff_of_subset (h i hi), hB.size]
  rw [sum_congr rfl step, sum_const, smul_eq_mul]

theorem pair_bound (hB : IsCover B) {x y : Pt m} (hxy : x ≠ y) :
    3 ≤ meetings B x y := by
  let R := support B x ∩ support B y
  have h : ∀ i ∈ R, ({x, y} : Finset _) ⊆ B i := by
    intro i hi
    simp only [R, mem_inter, mem_support] at hi
    exact insert_subset hi.1 (singleton_subset_iff.mpr hi.2)
  have needed : ∀ z ∈ (univ \ ({x, y} : Finset _)), 1 ≤ (R ∩ support B z).card := by
    intro z hz
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hz
    obtain ⟨i, hx, hy, hz⟩ := hB.covers x y z hxy (Ne.symm hz.2.1) (Ne.symm hz.2.2)
    exact card_pos.mpr ⟨i, by simp [R, hx, hy, hz]⟩
  have hsum := sum_le_sum needed
  rw [countOutside hB h, sum_const, smul_eq_mul, mul_one,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy] at hsum
  change 3 ≤ R.card
  by_contra! hle
  have hupper := Nat.mul_le_mul_right (m + 1 - 2) (show R.card ≤ 2 by omega)
  have hpos : 2 ≤ 2 * m + 1 := by
    simpa [card_pair hxy] using card_le_univ ({x, y} : Finset (Pt m))
  omega

theorem sum_meetings (hB : IsCover B) (x : Pt m) :
    (∑ y ∈ univ \ {x}, meetings B x y) = degree B x * m := by
  have inc : ∀ i ∈ support B x, ({x} : Finset _) ⊆ B i := by simp
  simpa [meetings, degree] using countOutside hB inc

theorem degree_bound (hm : 1 ≤ m) (hB : IsCover B) (x : Pt m) : 6 ≤ degree B x := by
  have h : ∀ y ∈ univ \ {x}, 3 ≤ meetings B x y := by
    intro y hy
    apply pair_bound hB
    exact Ne.symm (by simpa using hy)
  have hs := sum_le_sum h
  rw [sum_meetings hB, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, card_singleton] at hs
  apply Nat.le_of_mul_le_mul_right _ hm
  omega

/-- Equality at a point forces sharp multiplicity at all of its pairs. -/
theorem low_meetings (hB : IsCover B) {x y : Pt m} (hx : x ∈ low B) (hxy : x ≠ y) :
    meetings B x y = 3 := by
  have h : ∀ z ∈ univ \ {x}, 3 ≤ meetings B x z := by
    intro z hz
    exact pair_bound hB (Ne.symm (by simpa using hz))
  have heq : (∑ _z ∈ univ \ {x}, (3 : ℕ)) = ∑ z ∈ univ \ {x}, meetings B x z := by
    rw [sum_meetings hB, mem_low.mp hx, sum_const, smul_eq_mul,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton]
    omega
  exact ((sum_eq_sum_iff_of_le h).mp heq y (by simp [Ne.symm hxy])).symm

theorem sum_degree (B : Rows m b) (X : Finset (Pt m)) :
    (∑ x ∈ X, degree B x) = ∑ i, (B i ∩ X).card := by
  simpa [degree] using countOn B univ X

theorem total (hB : IsCover B) : (∑ x, degree B x) = b * (m + 1) := by
  rw [sum_degree]
  simp [hB.size]

/-- The degree bound rules out eleven or fewer rows outright when m ≥ 6. -/
theorem twelve_le (hm : 6 ≤ m) (hB : IsCover B) : 12 ≤ b := by
  have h : ∀ x ∈ univ, 6 ≤ degree B x := fun x _ => degree_bound (by omega) hB x
  have hs := sum_le_sum h
  rw [total hB, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  by_contra! hlt
  have hupper := Nat.mul_le_mul_right (m + 1) (show b ≤ 11 by omega)
  omega

/-- The low points contribute exactly one unit of deficit each below seven. -/
theorem low_bound (hm : 1 ≤ m) (hB : IsCover B) :
    7 * (2 * m + 1) ≤ b * (m + 1) + (low B).card := by
  have h : ∀ x ∈ univ, 7 ≤ degree B x + (if degree B x = 6 then 1 else 0) := by
    intro x _
    have hd := degree_bound hm hB x
    split <;> omega
  have hs := sum_le_sum h
  rw [sum_add_distrib, total hB, ← card_filter, sum_const, smul_eq_mul,
    card_univ, Fintype.card_fin, mul_comm] at hs
  exact hs

end TripleCover
