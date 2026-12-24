module
public import C1484.SevenMultiProjection

/-!
# Demand on rows disjoint from two low columns

If some triple through i,j is missed by the core and the visible rows,
then a residual row meets i and j. Each residual row through i can do
this for at most six partners. Charge one occurrence at a positive
partner count and another at a count of seven or more.
-/
@[expose] public section
open Finset C1484.Seven.Packed
namespace C1484.Seven.Multi

structure Position (X : Side) (C : Codes) (V : Column) (n b : ℕ) : Prop where
  lt : b < n
  ok : ∀ i r, (C i r).testBit b = true ↔ r ∈ project X V i

variable {A : Array6} {X : Side} {C : Codes} {V : Column}
  {n b : ℕ} {i j k : Point}

theorem width_on (h : Extension A X) (s : Position X C V n b) :
    (widthTest C n V).testBit b = true := by
  apply test_on s.lt
  intro r hr
  replace hr := member_iff.mp hr
  have sz : amount b (acc ((members (univ : Finset Point)).map fun i => C i r)) = 7 := by
    rw [card_acc (by decide), ← h.1 r]
    congr 1
    ext u
    simp [s.ok,project,hr]
  dsimp only
  rw [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨le_on s.lt sz.le,ge_on s.lt sz.ge⟩

theorem absent_row (h : Extension A X) (s : Position X C V n b)
    (bad : (absent A C n V i j k).testBit b = true) :
    ∃ r ∈ X i \ V, j ∈ (traceRow X r).erase i := by
  unfold absent at bad
  split at bad
  next e =>
    obtain ⟨ij,ik,jk,miss⟩ := e
    have size : ({i,j,k} : Finset Point).card = 3 := by
      rw [card_insert_of_notMem (by simp [ij,ik]),card_pair jk]
    rcases h.2 _ size with ⟨r,hr⟩|⟨r,hr⟩
    · simp only [insert_subset_iff,singleton_subset_iff,in_traceRow] at hr
      have hit : 0 < (A i ∩ A j ∩ A k).card :=
        card_pos.mpr ⟨r,mem_inter.mpr ⟨mem_inter.mpr ⟨hr.1,hr.2.1⟩,hr.2.2⟩⟩
      omega
    · simp only [insert_subset_iff,singleton_subset_iff,in_traceRow] at hr
      refine ⟨r,mem_sdiff.mpr ⟨hr.1,?_⟩,mem_erase.mpr ⟨ij.symm,in_traceRow.mpr hr.2.1⟩⟩
      intro rv
      have hit : (someBit (members V) (fun r => C i r &&& C j r &&& C k r)).testBit b = true := by
        apply some_on r (member_iff.mpr rv)
        simp [Nat.testBit_and,s.ok,project,hr,rv]
      rw [Nat.testBit_xor,hit,ones_at s.lt] at bad
      contradiction
  · simp at bad

theorem protected_on (h : Extension A X) (s : Position X C V n b) (e : X i ⊆ V) :
    (protectedMask A C n V i).testBit b = true := by
  unfold protectedMask
  rw [Nat.testBit_xor,ones_at s.lt]
  suffices off : (someBit (List.finRange 12) (fun j =>
      someBit (List.finRange 12) (fun k => if j < k then absent A C n V i j k else 0))).testBit b ≠ true by
    rw [Bool.eq_false_iff.mpr off]
    rfl
  intro on
  obtain ⟨_,mem,h1⟩ := or_at.mp on
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,mem,h2⟩ := or_at.mp h1
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  split at h2
  · obtain ⟨r,hr,_⟩ := absent_row h s h2
    exact (mem_sdiff.mp hr).2 (e (mem_sdiff.mp hr).1)
  · simp at h2

theorem deg_bound (h : Extension A X) (s : Position X C V n b) (i : Point) :
    amount b (deg A C n V i) ≤ (X i \ V).card * 6 := by
  unfold deg
  rw [card_acc (by decide)]
  let cover := fun r => (traceRow X r).erase i
  apply le_trans (b := ((X i \ V).biUnion cover).card)
  · apply card_le_card
    intro j hj
    obtain ⟨_,mem,on⟩ := or_at.mp (mem_filter.mp hj).2
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    exact mem_biUnion.mpr (absent_row h s on)
  · apply card_biUnion_le_card_mul
    intro r hr
    have mem : i ∈ traceRow X r := in_traceRow.mpr (mem_sdiff.mp hr).1
    unfold cover
    rw [card_erase_of_mem mem,h.1]

theorem cost_le (h : Extension A X) (s : Position X C V n b) (i : Point) :
    bit b (over 0 (deg A C n V i)) + bit b (over 6 (deg A C n V i)) ≤ (X i \ V).card := by
  have lim := deg_bound h s i
  generalize hd : deg A C n V i = d at *
  have a := over_spec b 0 d
  have c := over_spec b 6 d
  unfold bit
  cases ha : (over 0 d).testBit b <;> cases hc : (over 6 d).testBit b <;>
    simp [ha,hc,← card_pos] at a c ⊢ <;> omega

theorem residual_mass (h : Extension A X) (V : Column) :
    (∑ i : Point, (X i \ V).card) = (7 - V.card) * 7 := by
  have col (i : Point) :
      (X i \ V).card = ∑ r ∈ univ \ V, if r ∈ X i then 1 else 0 := by
    rw [← sum_filter,← card_eq_sum_ones]
    congr 1
    ext r
    simp [and_comm]
  simp_rw [col]
  rw [sum_comm]
  have row (r : Fin 7) : (∑ i : Point, if r ∈ X i then 1 else 0) = 7 := by
    rw [← sum_filter,← card_eq_sum_ones]
    exact h.1 r
  simp_rw [row]
  simp [card_sdiff_of_subset (subset_univ V)]

theorem total_on (h : Extension A X) (s : Position X C V n b) :
    (totalTest A C n V).testBit b = true := by
  apply le_on s.lt
  let f := fun i => over 0 (deg A C n V i)
  let g := fun i => over 6 (deg A C n V i)
  let pts := members (univ : Finset Point)
  let l := pts.map f ++ pts.map g
  have cost : (l.map (bit b)).sum ≤ (7 - V.card) * 7 := by
    rw [← residual_mass h V]
    simp only [l,pts,List.map_append,List.map_map,List.sum_append,member_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => cost_le h s i
  exact (acc_eq b l (by omega)).le.trans cost

end C1484.Seven.Multi
