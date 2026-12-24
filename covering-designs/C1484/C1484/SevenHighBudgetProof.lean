module
public import C1484.SevenHighBudget

/-! A row through i contributes exactly seven marks, including i itself.
For unassigned k reserve at least the two-column intersection lower bound. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

variable {A : Array6} {X : Side} {P Q : Finset Point} {i v z : Point} {C : Codes} {j N : ℕ}

theorem self_total (h : Admissible A X) (i : Point) :
    ∑ k : Point, (X i ∩ X k).card = 7 * (X i).card := by
  have same (k : Point) : X i ∩ X k = (X i).filter fun r => r ∈ X k := by ext; simp
  have per (r : Fin 7) : (∑ k : Point, if r ∈ X k then 1 else 0) = 7 := by
    have e := h.1.1 r
    rw [traceRow,card_filter] at e
    exact e
  simp_rw [same,card_filter]
  rw [sum_comm]
  simp_rw [per]
  simp [Nat.mul_comm]

theorem future_le (ca : Common A) (h : Admissible A X)
    (deg : ∀ i, (X i).card = highDeg z i) {k : Point} (ne : i ≠ k) :
    futureMin A z i k ≤ (X i ∩ X k).card := by
  have meet := meetings_min ca h.1 ne
  have capacity := card_le_univ (X i ∪ X k)
  rw [Fintype.card_fin] at capacity
  have add := card_union_add_card_inter (X i) (X k)
  rw [deg i,deg k] at add
  unfold meetings at meet
  unfold futureMin
  omega

theorem reserve_le (ca : Common A) (h : Admissible A X)
    (deg : ∀ i, (X i).card = highDeg z i) (inQ : i ∈ Q) :
    (∑ k ∈ Q, (X i ∩ X k).card) + reserve A Q z i ≤ 7 * highDeg z i := by
  have e : (∑ k ∈ Q, (X i ∩ X k).card) =
      ∑ k : Point, if k ∈ Q then (X i ∩ X k).card else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [e,reserve,← List.sum_toFinset _ (List.nodup_finRange 12),List.toFinset_finRange,
    ← sum_add_distrib, ← deg i, ← self_total h]
  refine sum_le_sum fun k _ => ?_
  by_cases inside : k ∈ Q
  · simp [inside]
  simp only [ite_eq_right inside, Nat.zero_add]
  exact future_le ca h deg (fun eq => inside (eq ▸ inQ))

private theorem flattened (l : List Point) (f : Point → List ℕ) :
    ((l.flatMap f).map (bit j)).sum = (l.map fun k => ((f k).map (bit j)).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

theorem occupied_sum (ok : Agrees P (read C j) X) (hi : i ∈ P) :
    ((occupied P C i).map (bit j)).sum = ∑ k ∈ P, (X i ∩ X k).card := by
  rw [occupied,flattened,member_sum]
  refine sum_congr rfl fun k hk => ?_
  have eq : X i ∩ X k = univ.filter fun r => r ∈ X i ∧ r ∈ X k := by ext; simp
  rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange 7),List.toFinset_finRange,
    eq,card_filter]
  refine sum_congr rfl fun r _ => ?_
  simp only [Function.comp_apply,bit,Nat.testBit_and, ← agree_at ok hi r,← agree_at ok hk r]
  cases (C i r).testBit j <;> cases (C k r).testBit j <;> rfl

theorem one_sum (ok : Agrees P (read C j) X) (hi : i ∈ P) (c : Column) :
    (((members c).map (C i)).map (bit j)).sum = (X i ∩ c).card := by
  have eq : X i ∩ c = c.filter fun r => r ∈ X i := by
    rw [filter_mem_eq_inter,inter_comm]
  rw [List.map_map,member_sum,eq,card_filter]
  refine sum_congr rfl fun r _ => ?_
  simp only [Function.comp_apply,bit,← agree_at ok hi r]
  cases (C i r).testBit j <;> rfl

theorem new_sum (ok : Agrees P (read C j) X) (c : Column) :
    ((newUse P C c).map (bit j)).sum = ∑ k ∈ P, (c ∩ X k).card := by
  rw [newUse,flattened,member_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [one_sum ok hk,inter_comm]

theorem highBudget_on (ca : Common A) (h : Admissible A X) (fresh : v ∉ P)
    (deg : ∀ i, (X i).card = if i = z then 5 else 4)
    (ok : Agrees P (read C j) X) (lt : j < N) :
    (highBudget A P v z C N (X v)).testBit j = true := by
  change ∀ i, (X i).card = highDeg z i at deg
  have cap (i : Point) : highDeg z i ≤ 5 := by unfold highDeg; split <;> omega
  simp only [highBudget,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · apply test_on lt
    intro i hi
    replace hi := member_iff.mp hi
    have cost := reserve_le ca h deg (show i ∈ insert v P from mem_insert_of_mem hi)
    rw [sum_insert fresh] at cost
    have := cap i
    apply le_on lt
    let l := (members (X v)).map (C i) ++ occupied P C i
    have eq : (l.map (bit j)).sum = (X i ∩ X v).card + ∑ k ∈ P, (X i ∩ X k).card := by
      rw [show l = _ from rfl, List.map_append,List.sum_append,
        one_sum ok hi, occupied_sum ok hi]
    have e := acc_eq j l (by omega)
    simp only [l,acc,List.foldr_append] at e
    unfold oldUse acc
    rw [e,eq]
    omega
  · have cost := reserve_le ca h deg (show v ∈ insert v P from mem_insert_self ..)
    rw [sum_insert fresh,inter_self,deg v] at cost
    have := cap v
    have eq := new_sum ok (X v)
    apply le_on lt
    rw [acc_eq _ _ (by omega),eq]
    omega

end C1484.Seven.Packed
