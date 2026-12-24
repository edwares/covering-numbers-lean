import ResidualCapacity
import Mathlib.Data.Finset.Powerset

/-! Four applications. No covering-project declarations are imported. -/
open Finset
namespace ResidualCapacity.Examples

/-- Five rows of width four cannot cover the triples on six points. -/
theorem six_points (R : Fin 5 → Finset (Fin 6)) (width : ∀ u, (R u).card ≤ 4) :
    ¬ Covers R (univ.powersetCard 3) := by
  apply excluded width
  have card (i j : Fin 6) (ne : j ≠ i) :
      (third (univ.powersetCard 3) i j).card = 4 := by
    have eq : third (univ.powersetCard 3) i j = univ \ ({i,j} : Finset (Fin 6)) := by
      apply filter_true_of_mem
      intro z hz
      exact ⟨insert z {i,j},mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_insert_of_notMem (mem_sdiff.mp hz).2,card_pair ne.symm]⟩,Subset.rfl⟩
    rw [eq,card_sdiff_of_subset (subset_univ _),card_pair ne.symm,card_fin]
  have each (i : Fin 6) : demand 4 (univ.powersetCard 3) i = 4 := by
    unfold demand
    have inner : (∑ j ∈ univ.erase i, rounded (third (univ.powersetCard 3) i j).card (4-2)) =
        ∑ _ ∈ univ.erase i, (2 : ℕ) := by
      refine sum_congr rfl fun j hj => ?_
      rw [card i j (mem_erase.mp hj).1]
      rfl
    rw [inner,sum_const,card_erase_of_mem (mem_univ i),card_fin]
    rfl
  simp_rw [each]
  simp

/-- On twelve remaining marks, three rows of eight have at most 24 slots. -/
theorem twelve_marks {U : Family (Fin 12)} (R : Fin 3 → Finset (Fin 12))
    (width : ∀ u, (R u).card ≤ 8) (large : 25 ≤ ∑ i, demand 8 U i) :
    ¬ Covers R U := by
  apply excluded width
  change 24 < ∑ i, demand 8 U i
  exact large

/-- The specialization with 134 incidences on the marks already used,
degree at least 13 and at most 24 residual incidences. -/
theorem two_units {U : Family (Fin 12)} (R : Fin 3 → Finset (Fin 12))
    (width : ∀ u, (R u).card ≤ 8) (cov : Covers R U)
    (used lower : Fin 12 → ℕ) (known : ∀ i, lower i ≤ used i)
    (totalUsed : ∑ i, used i = 134)
    (degrees : ∀ i, 13 ≤ used i + (through R {i}).card) :
    (∑ i, (lower i + demand 8 U i - 13)) ≤ 2 := by
  have forced := iterate_supported (slots_fit width) (shadow_supported cov) 2
  have cap := surplus_bound forced (fun _ => 13) used lower degrees known
  simp only [← demand_eq,totalUsed,sum_const,card_fin] at cap
  rw [show (12 : ℕ) • (13 : ℕ) = 156 by decide] at cap
  have size : (∑ u, (R u).card) ≤ 24 := by
    calc
      _ ≤ ∑ _ : Fin 3, (8 : ℕ) := sum_le_sum fun u _ => width u
      _ = 24 := by simp
  omega

/- Two distinct pairs have two of three possible extensions missed
on each side. The common third mark depends on the chosen sides. -/
def obligations : Family (Fin 5) :=
  {{0,1,2},{0,1,3},{0,1,4},{2,3,0},{2,3,1},{2,3,4}}

def group : Finset (Family (Fin 5)) :=
  {{{0,1,2},{0,1,3},{2,3,0},{2,3,1}},
   {{0,1,2},{0,1,4},{2,3,0},{2,3,4}},
   {{0,1,3},{0,1,4},{2,3,1},{2,3,4}}}

def lower (S : Finset (Fin 5)) : ℕ := if S = {0,1} ∨ S = {2,3} then 2 else 0

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem available : SideBounds obligations group lower := by
  intro X hx
  simp only [group,mem_insert,mem_singleton] at hx
  have two (S : Finset (Fin 5)) (h : S = {0,1} ∨ S = {2,3}) :
      2 ≤ (extra X S).card := by
    rcases h with rfl|rfl <;> rcases hx with rfl|rfl|rfl <;> decide +kernel
  constructor
  · rcases hx with rfl|rfl|rfl <;> decide +kernel
  intro S
  unfold lower
  split
  · exact two S (by assumption)
  · exact Nat.zero_le _

/-- A single calculation excludes all nine choices, including equal sides. -/
theorem nine_pairs : ∀ X ∈ group, ∀ Y ∈ group, ∀ R : Fin 1 → Finset (Fin 5),
    (∀ u, (R u).card ≤ 3) → ¬ Covers R (X ∩ Y) := by
  have large : 1 * 3 < ∑ i : Fin 5,
      iterate (slots 3) (commonDemand obligations lower lower (slots 3)) 1 {i} := by
    decide +kernel
  intro X x Y y R
  exact two_link_excluded available available 3 1 1 large X x Y y R (by decide)

end ResidualCapacity.Examples

#print axioms ResidualCapacity.Examples.six_points
#print axioms ResidualCapacity.Examples.twelve_marks
#print axioms ResidualCapacity.Examples.two_units
#print axioms ResidualCapacity.Examples.nine_pairs
