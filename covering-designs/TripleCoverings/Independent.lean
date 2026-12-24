import TripleCover
import Lean.Util.CollectAxioms

/- These checks use the library. The original proof stands on its own. -/
namespace Review
open Finset

def Sizes (X : Type*) (k : ℕ) : Set ℕ :=
  {n | ∃ F : Finset (Finset X), F.card = n ∧
      (∀ U ∈ F, U.card = k) ∧
      ∀ T : Finset X, T.card = 3 → ∃ U ∈ F, T ⊆ U}

theorem transfer {X Y : Type*} (e : X ≃ Y) {k n : ℕ} (h : n ∈ Sizes X k) :
    n ∈ Sizes Y k := by
  obtain ⟨F,rfl,hs,hc⟩ := h
  refine ⟨F.map e.finsetCongr.toEmbedding, card_map _, ?_, ?_⟩
  · intro U hU
    obtain ⟨W,hW,rfl⟩ := mem_map.mp hU
    exact (card_map e.toEmbedding).trans (hs W hW)
  · intro T hT
    obtain ⟨S, rfl⟩ := e.finsetCongr.surjective T
    rw [Equiv.finsetCongr_apply,card_map] at hT
    obtain ⟨U,hU,hSU⟩ := hc S hT
    refine ⟨e.finsetCongr U,mem_map.mpr ⟨U,hU,rfl⟩,?_⟩
    exact map_subset_map.mpr hSU

theorem least_for_any_ground (X : Type*) [Fintype X] (k : ℕ) (hk : 7 ≤ k)
    (hx : Fintype.card X = 2*k-1) :
    IsLeast (Sizes X k) (if 10 ≤ k then 14 else 13) := by
  rw [show (if 10 ≤ k then 14 else 13 : ℕ) = (if k ≤ 9 then 13 else 14) by
    split <;> split <;> omega]
  let e := Fintype.equivFinOfCardEq hx
  obtain ⟨hl, B,hs,hc,hb⟩ := TripleCover.covering_triples k hk
  refine ⟨transfer e.symm ⟨B,hb,hs,hc⟩, ?_⟩
  intro n hn
  obtain ⟨F,rfl,hsize,hcov⟩ := transfer e hn
  exact hl F hsize hcov

theorem proposition_three_rephrased (m : ℕ) (hm : m ≥ 6)
    (B : Fin 13 → Finset (Fin (2*m+1)))
    (hs : ∀ i, (B i).card = m+1)
    (hc : ∀ T : Finset (Fin (2*m+1)), T.card = 3 → ∃ i, T ⊆ B i) :
    (univ.filter (fun x : Fin (2*m+1) =>
      (univ.filter (fun i : Fin 13 => x ∈ B i)).card = 6)).card ≤ 2 := by
  apply TripleCover.at_most_two_low hm B
  refine ⟨hs, ?_⟩
  intro x y z hxy hxz hyz
  obtain ⟨i,h⟩ := hc {x,y,z} (card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩)
  exact ⟨i,h (by simp), h (by simp), h (by simp)⟩

theorem boundary_nonvacuous :
    ∃ B : Fin 13 → Finset (Fin 17), (∀ i, (B i).card = 9) ∧
    (∀ T : Finset (Fin 17), T.card = 3 → ∃ i, T ⊆ B i) ∧
    (univ.filter (fun x : Fin 17 =>
      (univ.filter (fun i : Fin 13 => x ∈ B i)).card = 6)).card = 2 := by
  obtain ⟨B,hB⟩ := TripleCover.upper13 (m := 8) (by decide) (by decide)
  refine ⟨B,hB.size,?_,?_⟩
  · intro T hT
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hT
    obtain ⟨i,a,b,c⟩ := hB.covers x y z hxy hxz hyz
    exact ⟨i, by rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]; exact ⟨a,b,c⟩⟩
  · have hu := TripleCover.at_most_two_low (m := 8) (by decide) B hB
    have hl := TripleCover.thirteen_low (m := 8) (by decide) hB
    change (TripleCover.low B).card = 2
    omega

/-- The data in verification/constructions.py at m=5, transposed into rows. -/
def belowRows : TripleCover.Rows 5 13 :=
  ![{0, 1, 2, 5, 7, 8},
    {0, 1, 3, 6, 8, 9},
    {0, 2, 3, 4, 8, 10},
    {1, 2, 3, 4, 7, 9},
    {0, 1, 4, 6, 7, 10},
    {0, 2, 4, 5, 6, 9},
    {1, 2, 3, 5, 6, 10},
    {0, 3, 5, 7, 9, 10},
    {1, 4, 5, 8, 9, 10},
    {2, 6, 7, 8, 9, 10},
    {3, 4, 5, 6, 7, 8},
    {4, 5, 6, 7, 8, 9},
    {5, 6, 7, 8, 9, 10}]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem threshold_sharp :
    TripleCover.IsCover belowRows ∧ (TripleCover.low belowRows).card = 4 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> decide +kernel

theorem boundary_forced (B : TripleCover.Rows 8 13) (h : TripleCover.IsCover B) :
    (TripleCover.low B).card = 2 ∧ ∀ x, x ∉ TripleCover.low B → TripleCover.degree B x = 7 := by
  have hu := TripleCover.at_most_two_low (m := 8) (by decide) B h
  have hl := TripleCover.thirteen_low (m := 8) (by decide) h
  have he : (TripleCover.low B).card = 2 := by omega
  refine ⟨he, ?_⟩
  have high : ∀ x ∈ univ, 7 ≤ TripleCover.degree B x + (if x ∈ TripleCover.low B then 1 else 0) := by
    intro x _
    have := TripleCover.degree_bound (m := 8) (by decide) h x
    simp only [TripleCover.mem_low]
    split <;> omega
  have eq : (∑ _x : TripleCover.Pt 8, (7 : ℕ)) =
      ∑ x, (TripleCover.degree B x + if x ∈ TripleCover.low B then 1 else 0) := by
    rw [sum_add_distrib, TripleCover.total h, ← card_filter, filter_mem_eq_inter, univ_inter,
        he, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
  intro x hx
  have hx' := (sum_eq_sum_iff_of_le high).mp eq x (mem_univ x)
  simpa only [ite_eq_right hx, add_zero] using hx'.symm

#print axioms threshold_sharp
#print axioms boundary_forced
#print axioms least_for_any_ground
#print axioms proposition_three_rephrased
#print axioms boundary_nonvacuous
end Review

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``Review.least_for_any_ground, ``Review.proposition_three_rephrased,
    ``Review.boundary_nonvacuous, ``Review.boundary_forced, ``Review.threshold_sharp]
  for thm in targets do
    for ax in (← Lean.collectAxioms thm) do
      unless allowed.contains ax do
        throwError m!"{thm} depends on unexpected axiom {ax}"
  logInfo m!"Checked the axiom dependencies of {targets.size} additional statements."
