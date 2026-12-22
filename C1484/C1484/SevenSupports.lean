module

public import C1484.SevenArithmetic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset

/-!
A support records the three common row indices containing a point.
Point labels are retained, so equal support columns are allowed.
-/
@[expose] public section
open Finset
namespace C1484.Seven

abbrev Index := Fin 6
abbrev Vertex := Fin 12
abbrev Support := Finset Index
abbrev Array6 := Vertex → Support

abbrev Common (X : Array6) : Prop :=
  (∀ i, (X i).card = 3) ∧
  (∀ r : Index, (univ.filter fun i => r ∈ X i).card = 6) ∧
  (∀ i j, ∃ r, r ∈ X i ∧ r ∈ X j)

def freq (X : Array6) (s : Support) : ℕ := (univ.filter fun i => X i = s).card

def pos : Fin 10 → Support := ![
  {0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3},
  {0,2,4}, {0,2,5}, {0,3,4}, {0,3,5}, {0,4,5}]

def neg (k : Fin 10) : Support := univ \ pos k

def weight (X : Array6) (k : Fin 10) : ℤ := (freq X (pos k) : ℤ) - freq X (neg k)

def weights (X : Array6) : Weights :=
  ⟨weight X 0, weight X 1, weight X 2, weight X 3, weight X 4,
   weight X 5, weight X 6, weight X 7, weight X 8, weight X 9⟩

theorem pos_inj : Function.Injective pos := by
  intro i j
  exact (by decide +kernel : ∀ i j, pos i = pos j → i = j) _ _

theorem neg_inj : Function.Injective neg := by
  intro i j
  exact (by decide +kernel : ∀ i j, neg i = neg j → i = j) _ _

theorem apart : Disjoint (univ.image pos) (univ.image neg) := by
  have h : ∀ i j, pos i ≠ neg j := by decide +kernel
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨j,_,e⟩ := mem_image.mp ht
  exact h i j e.symm

theorem split_triples :
    (univ : Support).powersetCard 3 = (univ.image pos ∪ univ.image neg) := by
  symm
  apply eq_of_subset_of_card_le
  · have hs : ∀ i, (pos i).card = 3 ∧ (neg i).card = 3 := by decide +kernel
    intro s h
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (hs i).1
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (hs i).2
  · rw [card_union_of_disjoint apart,card_image_of_injective _ pos_inj,
      card_image_of_injective _ neg_inj, card_powersetCard, card_univ,card_univ,
      Fintype.card_fin,Fintype.card_fin]
    decide

theorem by_type {X : Array6} (h : Common X) (f : Support → ℕ) :
    (∑ k, (freq X (pos k) * f (pos k) + freq X (neg k) * f (neg k))) = ∑ i, f (X i) := by
  have into : Set.MapsTo X ↑(univ : Finset Vertex) ↑((univ : Support).powersetCard 3) :=
    fun i _ => mem_powersetCard.mpr ⟨subset_univ _,h.1 i⟩
  rw [← sum_fiberwise_of_maps_to into (fun i => f (X i))]
  have fiber (s : Support) : (∑ i ∈ univ with X i = s, f (X i)) = freq X s * f s :=
    sum_const_nat fun _ hi => congrArg f (mem_filter.mp hi).2
  simp_rw [fiber]
  rw [split_triples, sum_union apart, sum_image pos_inj.injOn, sum_image neg_inj.injOn,
    sum_add_distrib]

theorem exclusive {X : Array6} (h : Common X) (k : Fin 10) :
    freq X (pos k) = 0 ∨ freq X (neg k) = 0 := by
  by_contra! bad
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero bad.1)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero bad.2)
  obtain ⟨r,hr,hs⟩ := h.2.2 i j
  rw [(mem_filter.mp hi).2] at hr
  rw [(mem_filter.mp hj).2] at hs
  exact (mem_sdiff.mp hs).2 hr

theorem row_sum {X : Array6} (h : Common X) (r : Index) :
    (∑ k, if r ∈ pos k then freq X (pos k) else freq X (neg k)) = 6 := by
  have s := by_type h (fun t => if r ∈ t then 1 else 0)
  rw [← sum_filter, ← card_eq_sum_ones, h.2.1] at s
  refine Eq.trans (sum_congr rfl ?_) s
  intro k _
  by_cases hr : r ∈ pos k <;> simp [neg,hr]

/-- A support occurring q times contributes at least 12 + 2q incidences
on its own three rows, since every other support meets it. -/
theorem freq_le {X : Array6} (h : Common X) (s : Support) : freq X s ≤ 3 := by
  by_cases empty : freq X s = 0
  · omega
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  have eq := (mem_filter.mp hj).2
  subst s
  have total : (∑ i, (X i ∩ X j).card) = 18 := by
    have one (i : Vertex) : (X i ∩ X j).card =
        ∑ r ∈ X j, if r ∈ X i then 1 else 0 := by
      rw [← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter,inter_comm]
    simp_rw [one]
    rw [sum_comm]
    have row (r : Index) : (∑ i, if r ∈ X i then 1 else 0) = 6 := by
      rw [← sum_filter, ← card_eq_sum_ones, h.2.1]
    simp_rw [row]
    rw [sum_const, h.1]
    rfl
  have le (i : Vertex) (_ : i ∈ (univ : Finset Vertex)) :
      1 + (if X i = X j then 2 else 0) ≤ (X i ∩ X j).card := by
    split
    next he => simp [he,h.1]
    next =>
      obtain ⟨r,hr,hs⟩ := h.2.2 i j
      exact card_pos.mpr ⟨r,mem_inter.mpr ⟨hr,hs⟩⟩
  have bound := sum_le_sum le
  rw [total,sum_add_distrib, ← sum_filter, sum_const, sum_const,card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at bound
  unfold freq
  omega

theorem weight_bound {X : Array6} (h : Common X) (k : Fin 10) :
    -3 ≤ weight X k ∧ weight X k ≤ 3 := by
  have := freq_le h (pos k)
  have := freq_le h (neg k)
  unfold weight
  omega

end C1484.Seven
