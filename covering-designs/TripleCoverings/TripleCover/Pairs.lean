module

public import TripleCover.Projection
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! A two-row obstruction. All inputs to the size test depend only on
the unmarked points and the visible rows. The test counts distinct points
even when several of them have the same projected support. -/
namespace TripleCover
open Finset

variable {m b : ℕ} {B : Rows m b} {V : Finset (Fin b)} {X : Finset (Pt m)}

/-- Union of the triples on X through u that no row indexed by V contains. -/
def missedStar (B : Rows m b) (X : Finset (Pt m)) (V : Finset (Fin b)) (u : Pt m) :
    Finset (Pt m) :=
  ((X.powersetCard 3).filter fun A => u ∈ A ∧ ∀ i ∈ V, ¬ A ⊆ B i).biUnion id

/-- If r omits u, each of these triples must lie in s. -/
theorem force_star (hB : IsCover B) {r s : Fin b} (hres : univ \ V = {r, s})
    {u : Pt m} (hu : u ∉ B r) : missedStar B X V u ⊆ B s := by
  intro w hw
  obtain ⟨A, hA, hw⟩ := mem_biUnion.mp hw
  obtain ⟨ha, huA, hmiss⟩ := mem_filter.mp hA
  have hex : ∃ i, A ⊆ B i := by
    obtain ⟨x, y, z, xy, xz, yz, he⟩ := card_eq_three.mp (mem_powersetCard.mp ha).2
    obtain ⟨i, hi⟩ := hB.covers x y z xy xz yz
    refine ⟨i, ?_⟩
    rw [he, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact hi
  obtain ⟨i, hi⟩ := hex
  have hir : i ∈ univ \ V := mem_sdiff.mpr ⟨mem_univ _, fun hiv => hmiss i hiv hi⟩
  rw [hres, mem_insert, mem_singleton] at hir
  rcases hir with h | h
  · subst i
    exact False.elim (hu (hi huA))
  · subst i
    exact hi hw

theorem force_pair (hB : IsCover B) {r s : Fin b} (hres : univ \ V = {r, s})
    {u v : Pt m} (hu : u ∉ B r) (hv : v ∉ B r) :
    missedStar B X V u ∪ missedStar B X V v ⊆ B s :=
  union_subset (force_star hB hres hu) (force_star hB hres hv)

/-- With at least m+3 points in X, every completion by two rows of size m+1
requires a distinct pair with combined star size at most m+1. -/
theorem small_pair (hB : IsCover B) (hres : (univ \ V).card = 2) (hx : m + 3 ≤ X.card) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ (missedStar B X V u ∪ missedStar B X V v).card ≤ m + 1 := by
  obtain ⟨r, s, _, hrs⟩ := card_eq_two.mp hres
  have htwo : 1 < (X \ B r).card := by
    have h := card_sdiff_add_card_inter X (B r)
    have hle := card_le_card (inter_subset_right : X ∩ B r ⊆ B r)
    rw [hB.size] at hle
    omega
  obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp htwo
  obtain ⟨hux, hur⟩ := mem_sdiff.mp hu
  obtain ⟨hvx, hvr⟩ := mem_sdiff.mp hv
  exact ⟨u, hux, v, hvx, hne, (card_le_card (force_pair hB hrs hur hvr)).trans (hB.size s).le⟩

def LargePairs (B : Rows m b) (X : Finset (Pt m)) (V : Finset (Fin b)) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → m + 2 ≤ (missedStar B X V u ∪ missedStar B X V v).card

theorem pair_obstruction (hB : IsCover B) (hres : (univ \ V).card = 2)
    (hx : m + 3 ≤ X.card) (hp : LargePairs B X V) : False := by
  obtain ⟨u, hu, v, hv, hne, hle⟩ := small_pair hB hres hx
  have := hp u hu v hv hne
  omega

/-- Applies the pair test to the case of two common rows.
The hypothesis is an explicit obligation on the visible instances. -/
theorem no_two_of_pair_bound (hm : 6 ≤ m)
    (hp : ∀ B : Rows m 13, IsCover B → ∀ T : Marks B, T.common.card = 2 →
      LargePairs B T.outside T.visible) : NoCase m 2 := by
  intro B hB T hc
  change T.common.card = 2 at hc
  have hres : T.residual.card = 2 := by rw [T.residual_card hB, hc]
  have hx : m + 3 ≤ T.outside.card := by rw [T.outside_card]; omega
  exact pair_obstruction hB hres hx (hp B hB T hc)

end TripleCover
