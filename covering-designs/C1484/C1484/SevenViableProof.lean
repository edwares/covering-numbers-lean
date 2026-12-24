module
public import C1484.SevenViableStep

/-! The total degree budget and correctness of the whole viable mask. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

variable {A : Array6} {P D : Finset Point} {v : Point} {X : Side}
    {C : Codes} {j N : ℕ}

theorem budget_split (fresh : v ∉ P) :
    budget D (insert v P) X =
      remaining P v D + (X v).card + ∑ i ∈ P, (X i).card := by
  rw [Nat.add_assoc, ← sum_insert (f:=fun i => (X i).card) fresh]
  have e : (∑ i ∈ insert v P, (X i).card) =
      ∑ i : Point, if i ∈ insert v P then (X i).card else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [e,budget,remaining,← List.sum_toFinset _ (List.nodup_finRange 12),
    List.toFinset_finRange, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ insert v P <;> simp [hi]

private theorem sum_columns (C : Codes) (j : ℕ) (l : List Point) :
    ((l.flatMap fun i => (List.finRange 7).map (C i)).map (bit j)).sum =
      (l.map fun i => (read C j i).card).sum := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [List.map_map,← List.sum_toFinset _ (List.nodup_finRange 7),List.toFinset_finRange,
      read,card_filter]
    refine sum_congr rfl fun r _ => ?_
    simp only [Function.comp_apply,bit]
    cases (C i r).testBit j <;> rfl

theorem budget_on (h : Admissible A X) (fresh : v ∉ P) (low : D = lowSet X)
    (ok : Agrees P (read C j) X) (lt : j < N) :
    (budgetTest P v D C N (X v)).testBit j = true := by
  have bound : budget D (insert v P) X ≤ 49 := budget_le h low (fun _ _ => rfl)
  rw [budget_split fresh] at bound
  have eq : ((((members P).flatMap fun i => (List.finRange 7).map (C i))).map (bit j)).sum =
      ∑ i ∈ P, (X i).card := by
    rw [sum_columns, member_sum]
    exact sum_congr rfl (fun i hi => by rw [ok i hi])
  have sm : remaining P v D + (X v).card ≤ 49 := by omega
  simp only [budgetTest,ite_eq_left sm,total]
  apply le_on lt
  rw [acc_eq _ _ (by omega),eq]
  omega

theorem viable_on (ca : Common A) (h : Admissible A X) (fresh : v ∉ P)
    (low : D = lowSet X) (ok : Agrees P (read C j) X) (order : OrderedStep X P (X v))
    (lt : j < N) : (viable A P v D C N (X v)).testBit j = true := by
  have adv : Advance A P v X := advance_of_agrees ca h fresh (fun _ _ => rfl)
  simp only [viable,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨row_on h fresh ok lt,order_on ok order lt⟩,budget_on h fresh low ok lt⟩,
    pair_on adv low ok lt⟩,triple_on adv ok lt⟩,ones_at lt⟩

theorem viable_bounded {c : Column} : viable A P v D C N c < 2 ^ N :=
  Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0 < 1))

end C1484.Seven.Packed
