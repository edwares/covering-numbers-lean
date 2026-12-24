module

public import C1484.SevenPackedBits

/-! Sorting is a cache optimization only. Every mask asserted by the circuit
    supplies a genuine fourth point in the mathematical definition of demand. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

@[simp] theorem memo_eq {α : Type} (f : Point → α) : memo f = f := by
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem exchange (i j : Point) (S : Finset Point) :
    insert (min i j) (insert (max i j) S) = insert i (insert j S) := by
  rcases le_total i j with h|h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,insert_comm]

private theorem pair (i j : Point) :
    ({min i j,max i j} : Finset Point) = {i,j} :=
  exchange i j ∅

private theorem three (i j k : Point) :
    ({min (min i j) k, min (max i j) (max (min i j) k),
      max (max i j) (max (min i j) k)} : Finset Point) = {i,j,k} := by
  rw [pair, pair_comm (max i j) (max (min i j) k),
      exchange,pair_comm k (max i j),exchange]

private theorem threeToFour (a b c d : Point) :
    ({min a c, min (max a c) (min b d), max (max a c) (min b d),max b d} :
        Finset Point) = {a,b,c,d} := by
  rw [exchange (max a c) (min b d), exchange, pair,insert_comm c b]

private theorem fourSet (i j k z : Point) :
    ({min (min i j) (min k z),
      min (max (min i j) (min k z)) (min (max i j) (max k z)),
      max (max (min i j) (min k z)) (min (max i j) (max k z)),
      max (max i j) (max k z)} : Finset Point) = {i,j,k,z} := by
  rw [threeToFour, exchange, pair]

variable {A : Array6} {X Y : Side} {T : Test} {b : ℕ}

theorem fast_miss (h : Lane A X Y T b) (i j k z : Point)
    (on : (fast T i j k z).testBit b = true) :
    ¬ hits A {i,j,k,z} ∧ ¬ hits X {i,j,k,z} ∧ ¬ hits Y {i,j,k,z} := by
  simp only [fast, memo_eq] at on
  rw [← fourSet i j k z]
  exact no_quad h _ _ _ _ on

def Need (U : Family) (S : Finset Point) : Prop :=
  S.card = 3 ∧ ∃ q ∈ U, S ⊆ q

theorem triple_miss (h : Lane A X Y T b) (i j k : Point)
    (on : (triple T i j k).testBit b = true) : Need (missed A X Y) {i,j,k} := by
  unfold triple at on
  split at on
  · simp at on
  next diff =>
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at diff
    have c : ({i,j,k} : Finset Point).card = 3 := by
      rw [card_insert_of_notMem (by simp [diff]), card_pair diff.2]
    obtain ⟨w,hw,atW⟩ := or_at.mp on
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
    split at atW
    · simp at atW
    next out =>
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at out
      have fresh : z ∉ ({i,j,k} : Finset Point) := by simp [out]
      have bad := fast_miss h i j k z atW
      rw [pair_comm k z,insert_comm j z,insert_comm i z] at bad
      refine ⟨c,insert z {i,j,k},mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _,?_⟩,bad⟩,subset_insert ..⟩
      rw [card_insert_of_notMem fresh, c]

theorem ordered_miss (h : Lane A X Y T b) (i j k : Point)
    (on : (ordered T i j k).testBit b = true) : Need (missed A X Y) {i,j,k} := by
  simp only [ordered,memo_eq] at on
  rw [← three i j k, ← max_assoc (max i j) (min i j) k,
    max_eq_left (show min i j ≤ max i j from (min_le_left i j).trans (le_max_left i j))]
  exact triple_miss h _ _ _ on

theorem need_third {U : Family} (i j k : Point) (h : Need U {i,j,k}) :
    k ∈ third U i j := by
  obtain ⟨sz,q,hq,sub⟩ := h
  have ij : i ≠ j := by
    rintro rfl
    rw [insert_idem] at sz
    have ub := card_insert_le i {k}
    simp only [card_singleton] at ub
    omega
  have ki : k ≠ i := by
    rintro rfl
    rw [insert_comm, insert_eq_of_mem (mem_singleton_self k)] at sz
    have ub := card_insert_le j {k}
    simp only [card_singleton] at ub
    omega
  have kj : k ≠ j := by
    rintro rfl
    rw [insert_eq_of_mem (mem_singleton_self k)] at sz
    have ub := card_insert_le i {k}
    simp only [card_singleton] at ub
    omega
  rw [third,ite_eq_right ij]
  exact mem_filter.mpr ⟨mem_univ _,ki,kj,q,hq,sub (by simp),sub (by simp),sub (by simp)⟩

theorem pc_bound (h : Lane A X Y T b) (i j : Point) :
    value b (pc T i j) ≤ (third (missed A X Y) i j).card := by
  simp only [pc,memo_eq]
  apply (count_points b _).trans
  let S := third (missed A X Y) i j
  calc
    _ ≤ ∑ k : Point, if k ∈ S then 1 else 0 := by
      apply sum_le_sum
      intro k _
      by_cases hk : k ∈ S
      · rw [ite_eq_left hk]
        exact bound_bit _ _
      rw [ite_eq_right hk]
      apply Nat.le_zero.mpr
      unfold bit
      apply Bool.toNat_eq_zero.mpr
      apply Bool.eq_false_iff.mpr
      intro on
      have need := ordered_miss h (min i j) (max i j) k on
      rw [exchange] at need
      exact hk (need_third i j k need)
    _ = S.card := by simp

end C1484.Seven.Packed
