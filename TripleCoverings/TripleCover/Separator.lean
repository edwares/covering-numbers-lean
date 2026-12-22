module

public import TripleCover.Projection

@[expose] public section

/-! Section 2, equations (1) and (2). K can be any superset of the supports
actually used. All sums are finite. A weight is required only for visible rows. -/
namespace TripleCover.Marks
open Finset

variable {m : ℕ} {B : Rows m 13} (T : Marks B)

/-- Number of marks present in row i. -/
def markCount (i : Fin 13) := (B i ∩ T.marked).card

def frequency (P : Finset (Fin 13)) := (T.outside.filter fun u => T.projected u = P).card

theorem capacity (hB : IsCover B) (i : Fin 13) :
    (B i ∩ T.outside).card + T.markCount i = m + 1 := by
  rw [outside, ← inter_sdiff_assoc, inter_univ, markCount, card_sdiff_add_card_inter, hB.size]

theorem mass (hB : IsCover B) {K : Finset (Finset (Fin 13))}
    (hK : ∀ u ∈ T.outside, T.projected u ∈ K) {i : Fin 13} (hi : i ∈ T.visible) :
    (∑ P ∈ K with i ∈ P, T.frequency P) + T.markCount i = m + 1 := by
  have hs := sum_fiberwise_of_maps_to' hK (fun P => if i ∈ P then (1 : ℕ) else 0)
  have hfreq : ∀ P ∈ K, (∑ _u ∈ T.outside with T.projected _u = P,
      if i ∈ P then (1 : ℕ) else 0) = if i ∈ P then T.frequency P else 0 := by
    intro P _
    by_cases h : i ∈ P <;> simp [h, frequency]
  rw [sum_congr rfl hfreq, ← sum_filter] at hs
  have heq : (T.outside.filter fun u => i ∈ T.projected u) = B i ∩ T.outside := by
    ext u
    simp [projected, hi, and_comm]
  rw [hs, ← card_filter, heq, T.capacity hB]

/-- Weighted incidence count before grouping equal supports. -/
theorem weighted (hB : IsCover B) (w : Fin 13 → ℤ) :
    (∑ u ∈ T.outside, ∑ i ∈ T.projected u, w i) =
    ∑ i ∈ T.visible, ((m : ℤ) + 1 - T.markCount i) * w i := by
  have eq (u : Pt m) : T.projected u = T.visible.filter fun i => u ∈ B i := by
    ext i
    simp [projected]
  simp only [eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul]
  have hcap := T.capacity hB i
  congr 1
  omega

/-- A single valid separator at the initial parameter rules out this K
for all m ≥ 6. Its slope and intercept are checked with exact integers. -/
theorem separator (hm : 6 ≤ m) (hB : IsCover B) {K : Finset (Finset (Fin 13))}
    (hK : ∀ u ∈ T.outside, T.projected u ∈ K) (w : Fin 13 → ℤ)
    (hpos : ∀ P ∈ K, 0 ≤ ∑ i ∈ P, w i)
    (hslope : (∑ i ∈ T.visible, w i) ≤ 0)
    (hbase : (∑ i ∈ T.visible, (7 - (T.markCount i : ℤ)) * w i) < 0) :
    False := by
  have hnonneg := sum_nonneg (fun u hu => hpos _ (hK u hu))
  rw [T.weighted hB w] at hnonneg
  have hnonpos := Int.mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (m : ℤ) - 6 by omega) hslope
  have split (i : Fin 13) :
      ((m : ℤ) + 1 - T.markCount i) * w i =
      ((m : ℤ) - 6) * w i + (7 - (T.markCount i : ℤ)) * w i := by
    rw [← Int.add_mul]
    congr 1
    omega
  simp only [split, sum_add_distrib, ← mul_sum] at hnonneg
  omega

end TripleCover.Marks
