module

public import TripleCover.Lower
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# A separate, unconditional bound at large parameter values

Thirteen six-subsets on thirteen positions cannot have every pair of
distinct subsets meeting in exactly three positions. To see this, assign
a weight mod 5 to each subset and output the total at each position.
Each input can be recovered by doubling the sum of outputs over its
subset and subtracting the sum of all outputs. Thus the map is onto.
But an all-ones output would force every weight to be 4, a contradiction.
This argument uses no enumeration of support graphs.
-/

namespace TripleCover
namespace Incidence
open Finset
abbrev Vec := Fin 13 → Fin 5
variable (S : Fin 13 → Finset (Fin 13))

def value (c : Vec) (i : Fin 13) : ℕ :=
  ∑ j, if i ∈ S j then (c j).val else 0

def encode (c : Vec) : Vec := fun i => ⟨value S c i % 5, Nat.mod_lt _ (by decide)⟩

theorem sum_on (c : Vec) (T : Finset (Fin 13)) :
    ∑ i ∈ T, value S c i = ∑ j, (T ∩ S j).card * (c j).val := by
  unfold value
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 2

variable (sizes : ∀ j, (S j).card = 6)
         (pairs : ∀ x y, x ≠ y → (S x ∩ S y).card = 3)

include sizes in
theorem total (c : Vec) :
    ∑ i, value S c i = 6 * ∑ j, (c j).val := by
  rw [sum_on, mul_sum]
  simp only [univ_inter, sizes]

include sizes pairs in
theorem local_sum (c : Vec) (x : Fin 13) :
    ∑ i ∈ S x, value S c i = 3 * ∑ j, (c j).val + 3 * (c x).val := by
  rw [sum_on]
  have h : ∀ j ∈ (univ : Finset (Fin 13)),
      (S x ∩ S j).card * (c j).val =
        3 * (c j).val + (if x = j then 3 * (c j).val else 0) := by
    intro j _
    by_cases he : x = j
    · subst j
      simp only [inter_self, sizes, ite_true]
      omega
    · simp [he, pairs x j he]
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left (mem_univ x)]

include sizes pairs in
theorem injective : Function.Injective (encode S) := by
  intro c d h
  have same (T : Finset (Fin 13)) :
      (∑ i ∈ T, value S c i) % 5 = (∑ i ∈ T, value S d i) % 5 := by
    rw [sum_nat_mod T 5 (value S c),sum_nat_mod T 5 (value S d)]
    change (∑ i ∈ T, (encode S c i).val) % 5 = (∑ i ∈ T, (encode S d i).val) % 5
    rw [h]
  funext x
  apply Fin.ext
  have hu := same univ
  have hs := same (S x)
  rw [total S sizes, total S sizes] at hu
  rw [local_sum S sizes pairs, local_sum S sizes pairs] at hs
  omega

include sizes pairs in
theorem impossible : False := by
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective (injective S sizes pairs) (fun _ => 1)
  have same (T : Finset (Fin 13)) :
      (∑ i ∈ T, value S c i) % 5 = T.card % 5 := by
    rw [sum_nat_mod]
    change (∑ i ∈ T, (encode S c i).val) % 5 = _
    rw [hc]
    simp
  have hu := same univ
  rw [total S sizes, card_univ, Fintype.card_fin] at hu
  have wt : ∀ x ∈ (univ : Finset (Fin 13)), (c x).val = 4 := by
    intro x _
    have hs := same (S x)
    rw [local_sum S sizes pairs, sizes] at hs
    omega
  rw [sum_const_nat wt, card_univ, Fintype.card_fin] at hu
  omega
end Incidence

open Finset
theorem at_most_twelve_low {m : ℕ} {B : Rows m 13} (hB : IsCover B) :
    (low B).card ≤ 12 := by
  by_contra! many
  obtain ⟨A,_,ss,hc⟩ := exists_subsuperset_card_eq (empty_subset (low B))
    (n := 13) (by simp) (by omega)
  let e : A ≃ Fin 13 := Fintype.equivFinOfCardEq (by simpa using hc)
  let v : Fin 13 → Pt m := fun j => (e.symm j).val
  have lv (j) : v j ∈ low B := ss (e.symm j).property
  apply Incidence.impossible (fun j => support B (v j))
  · exact fun j => mem_low.mp (lv j)
  · intro x y h
    apply low_meetings hB (lv x)
    exact fun he => h (e.symm.injective (Subtype.ext he))

theorem lower14_large {m b : ℕ} (hm : 19 ≤ m) (h : Achievable m b) : 14 ≤ b := by
  have h6 : 6 ≤ m := by omega
  have hb : 12 ≤ b := by
    obtain ⟨B,H⟩ := h
    exact twelve_le h6 H
  have forbid : ¬ Achievable m 13 := by
    rintro ⟨B,H⟩
    have := at_most_twelve_low H
    have := thirteen_low h6 H
    omega
  by_contra! lt
  have cases : b = 12 ∨ b = 13 := by omega
  rcases cases with rfl | rfl
  · obtain ⟨B,H,_⟩ := twelve_forces_four h6 h
    exact forbid ⟨B,H⟩
  · exact forbid h
end TripleCover
