module

public import C1484.SevenFastCount

/-! Combined pair tests and incidence reserves for a four-entry candidate. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

variable {A : Array6} {X : Side} {C : Codes} {j N : ℕ} {P : Finset Point}
    {v i z : Point} {r s t u : Fin 7}

theorem shared4_on (ca : Common A) (h : Admissible A X) (fresh : v ∉ P)
    (deg : ∀ i, (X i).card = highDeg z i) (ok : Agrees P (read C j) X)
    (lt : j < N) (hi : i ∈ P) (four : members (X v) = [r,s,t,u]) :
    (shared4 A P v z C N r s t u i).testBit j = true := by
  have cost := reserve_le ca h deg (show i ∈ insert v P from mem_insert_of_mem hi)
  rw [sum_insert fresh] at cost
  have cap : highDeg z i ≤ 5 := by unfold highDeg; split <;> omega
  have used : amount j (oldUse P C i) = ∑ k ∈ P, (X i ∩ X k).card := by
    rw [oldUse,acc_eq _ _ (by rw [occupied_sum ok hi]; omega),occupied_sum ok hi]
  have f (n w : ℕ) (hw : w.testBit j = true ↔ n ≤ (X i ∩ X v).card) :
      (w &&& over (7 * highDeg z i - reserve A (insert v P) z i - n)
        (oldUse P C i)).testBit j = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,Nat.testBit_and,Bool.and_eq_true,hw,over_spec]
    omega
  have eq := sortedBits_iff j (C i r) (C i s) (C i t) (C i u)
  dsimp only at eq
  rw [shared_size ok hi four] at eq
  obtain ⟨e1,e2,e3,e4⟩ := eq
  have nz : v ≠ i := fun e => fresh (e ▸ hi)
  have minimum := meetings_min ca h.1 nz
  rw [meetings,inter_comm (X v)] at minimum
  have lower : 1 ≤ (X i ∩ X v).card := by
    have add := card_union_add_card_inter (X i) (X v)
    have ub := card_le_univ (X i ∪ X v)
    rw [Fintype.card_fin] at ub
    rw [deg i,deg v] at add
    have di : 4 ≤ highDeg z i := by unfold highDeg; split <;> omega
    have dv : 4 ≤ highDeg z v := by unfold highDeg; split <;> omega
    omega
  simp only [shared4]
  rw [Nat.testBit_and,Bool.and_eq_true]
  constructor
  · split
    · exact e2.mpr (by omega)
    · exact e1.mpr lower
  · simp only [Nat.testBit_xor,Nat.testBit_or,ones_at lt,
      f _ _ e1,f _ _ e2,f _ _ e3,f _ _ e4]
    rfl

theorem quick_on (ca : Common A) (h : Admissible A X) (fresh : v ∉ P)
    (deg : ∀ i, (X i).card = if i = z then 5 else 4)
    (ok : Agrees P (read C j) X) (order : OrderedStep X P (X v)) (lt : j < N) :
    (quick A P v z C N (X v)).testBit j = true := by
  change ∀ i, (X i).card = highDeg z i at deg
  unfold quick
  split
  next r s t u four =>
    have adv : Advance A P v X := advance_of_agrees ca h fresh (fun _ _ => rfl)
    simp only [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_,?_⟩,row_on h fresh ok lt⟩,order_on ok order lt⟩,
      triple_on adv ok lt⟩,ones_at lt⟩
    · apply test_on lt
      intro i hi
      exact shared4_on ca h fresh deg ok lt (member_iff.mp hi) four
    · have cost := reserve_le ca h deg (show v ∈ insert v P from mem_insert_self ..)
      rw [sum_insert fresh,inter_self,deg v] at cost
      apply le_on lt
      rw [cost4_eq h ok four]
      omega
  · rw [Nat.testBit_and,Bool.and_eq_true]
    have low : ∅ = lowSet X := by
      ext i
      simp only [mem_lowSet,deg,highDeg]
      split <;> simp
    exact ⟨highBudget_on ca h fresh deg ok lt, viable_on ca h fresh low ok order lt⟩

end C1484.Seven.Packed
