module

public import TripleCover.Tail15
public import TripleCover.Rank
public import TripleCover.Three
public import TripleCover.Upper
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Connect the row formulation to ordinary families of distinct subsets. -/
namespace TripleCover
open Finset

def Covers {v : ℕ} (k : ℕ) (F : Finset (Finset (Fin v))) : Prop :=
  (∀ A ∈ F, A.card = k) ∧
  ∀ T : Finset (Fin v), T.card = 3 → ∃ A ∈ F, T ⊆ A

def ExactValue (v k b : ℕ) : Prop :=
  (∀ F : Finset (Finset (Fin v)), Covers k F → b ≤ F.card) ∧
  (∃ F : Finset (Finset (Fin v)), Covers k F ∧ F.card = b)

theorem enumerate {m : ℕ} {F : Finset (Finset (Pt m))} (hf : Covers (m+1) F) :
    Achievable m F.card := by
  let e := F.equivFin
  let B : Rows m F.card := fun j => (e.symm j).val
  refine ⟨B, fun j => hf.1 _ (e.symm j).property, ?_⟩
  intro x y z xy xz yz
  obtain ⟨A,hA,sub⟩ := hf.2 {x,y,z} (card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩)
  refine ⟨e ⟨A,hA⟩, ?_⟩
  simp only [B, Equiv.symm_apply_apply]
  exact ⟨sub (by simp),sub (by simp),sub (by simp)⟩

theorem distinct_rows {m b : ℕ} (h : Achievable m b) :
    ∃ F : Finset (Finset (Pt m)), Covers (m+1) F ∧ F.card ≤ b := by
  obtain ⟨B,hB⟩ := h
  refine ⟨univ.image B, ⟨?_,?_⟩, card_image_le.trans (by simp)⟩
  · intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hB.size i
  · intro T ht
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp ht
    obtain ⟨i,a,b',c⟩ := hB.covers x y z xy xz yz
    exact ⟨B i,mem_image_of_mem B (mem_univ i),by rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]; exact ⟨a,b',c⟩⟩

theorem exact_of_rows {m b : ℕ} (hu : Achievable m b)
    (hl : ∀ {n : ℕ}, Achievable m n → b ≤ n) :
    ExactValue (2*m+1) (m+1) b := by
  have lb : ∀ F : Finset (Finset (Pt m)), Covers (m+1) F → b ≤ F.card :=
    fun _ hf => hl (enumerate hf)
  obtain ⟨F,hF,le⟩ := distinct_rows hu
  exact ⟨lb, F, hF, le.antisymm (lb F hF)⟩

/-- An unconditional infinite subfamily, independent of the graph search. -/
theorem exact_large (k : ℕ) (hk : 15 ≤ k) : ExactValue (2*k-1) k 14 := by
  obtain _ | m := k
  · omega
  rw [show 2*(m+1)-1 = 2*m+1 by omega]
  exact exact_of_rows (upper14 (by omega)) (lower14_from14 (by omega))

/-- All that is required for the full formula is two multiplicity exclusions
at each of the eight values m = 6,...,13. These are explicit hypotheses. -/
theorem exact_of_cases
    (hcases : ∀ m : ℕ, 6 ≤ m → m ≤ 13 → NoCase m 1 ∧ NoCase m 2)
    (k : ℕ) (hk : 7 ≤ k) :
    ExactValue (2*k-1) k (if k ≤ 9 then 13 else 14) := by
  by_cases hl : 15 ≤ k
  · rw [ite_eq_right (show ¬ k ≤ 9 by omega)]
    exact exact_large k hl
  obtain _ | m := k
  · omega
  have hm : 6 ≤ m := by omega
  obtain ⟨h1,h2⟩ := hcases m hm (by omega)
  rw [show 2*(m+1)-1 = 2*m+1 by omega, show (if m+1 ≤ 9 then 13 else 14 : ℕ) = (if m ≤ 8 then 13 else 14) by split <;> split <;> omega]
  exact exact_of_rows (upper hm) (lower_of_cases hm h1 h2)

end TripleCover
