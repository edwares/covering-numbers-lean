module
public import C1484.SevenViableCount

/-! Each capacity, ordering, pair and triple condition preserves all valid extensions. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

variable {A : Array6} {P D : Finset Point} {v : Point} {X : Side}
    {C : Codes} {j N : ℕ}

theorem agree_at (ok : Agrees P (read C j) X) {i : Point} (hi : i ∈ P) (r : Fin 7) :
    (C i r).testBit j = true ↔ r ∈ X i := by
  rw [← ok i hi]
  simp [read]

theorem row_on (h : Admissible A X) (fresh : v ∉ P)
    (ok : Agrees P (read C j) X) (lt : j < N) :
    (rowTest P C N (X v)).testBit j = true := by
  apply test_on lt
  intro r _
  have sz : amount j (acc ((members P).map fun i => C i r)) = (partialRow X P r).card := by
    rw [card_acc (by decide)]
    congr 1
    ext i
    simp only [partialRow,mem_filter]
    exact and_congr_right fun hi => agree_at ok hi r
  have cap := capacity_of_agrees h.1 (P:=insert v P) (X:=X) (fun _ _ => rfl) r
  have eq : (partialRow X (insert v P) r).card =
      (partialRow X P r).card + (if r ∈ X v then 1 else 0) := by
    unfold partialRow
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [fresh])]
    · simp
  rw [eq,card_insert_of_notMem fresh] at cap
  dsimp only
  rw [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨le_on lt (by omega),ge_on lt (by omega)⟩

theorem order_on (ok : Agrees P (read C j) X) (order : OrderedStep X P c)
    (lt : j < N) : (orderTest P C N c).testBit j = true := by
  apply test_on lt
  intro r _
  split
  · exact ones_at lt
  next nr =>
    apply test_on lt
    intro s hs
    split
    next rs =>
      have ex : ∃ i ∈ P, (C i r ^^^ C i s).testBit j = true := by
        by_contra! bad
        apply nr (order r s rs _ (member_iff.mp hs))
        intro i hi
        rw [← agree_at ok hi r, ← agree_at ok hi s]
        have e := bad i hi
        rw [Nat.testBit_xor] at e
        cases a : (C i r).testBit j <;> cases b : (C i s).testBit j <;> simp_all
      obtain ⟨i,hi,good⟩ := ex
      exact some_on i (member_iff.mpr hi) good
    · exact ones_at lt

theorem pair_on (h : Advance A P v X) (low : D = lowSet X)
    (ok : Agrees P (read C j) X) (lt : j < N) :
    (pairTest A P v D C N (X v)).testBit j = true := by
  apply test_on lt
  intro i hi
  replace hi := member_iff.mp hi
  have sz : amount j (acc ((members (X v)).map (C i))) = (X v ∩ X i).card := by
    rw [card_acc (by decide)]
    congr 1
    ext r
    simp [agree_at ok hi]
  dsimp only
  rw [Nat.testBit_and,Bool.and_eq_true]
  obtain ⟨mn,exactly⟩ := h.2.1 i hi
  unfold meetings at mn exactly
  refine ⟨ge_on lt (by omega),?_⟩
  split
  next tight =>
    simp only [low,mem_lowSet] at tight
    have := exactly tight
    exact le_on lt (by omega)
  · exact ones_at lt

theorem triple_on (h : Advance A P v X) (ok : Agrees P (read C j) X) (lt : j < N) :
    (tripleTest A P v C N (X v)).testBit j = true := by
  apply test_on lt
  intro i hi
  apply test_on lt
  intro k hk
  replace hi := member_iff.mp hi
  replace hk := member_iff.mp hk
  split
  next skip =>
    have sub : ({i,k} : Finset Point) ⊆ P := by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hi,hk⟩
    have cov := h.2.2 {i,k} (mem_powersetCard.mpr ⟨sub,card_pair skip.1.ne⟩)
    rcases cov with ⟨r,e⟩|⟨r,e⟩
    · simp only [insert_subset_iff,singleton_subset_iff,in_traceRow] at e
      have pos := card_pos.mpr (show (A v ∩ A i ∩ A k).Nonempty from
        ⟨r,mem_inter.mpr ⟨mem_inter.mpr ⟨e.1,e.2.1⟩,e.2.2⟩⟩)
      exact False.elim (Nat.ne_of_gt pos skip.2)
    · simp only [insert_subset_iff,singleton_subset_iff,in_traceRow] at e
      apply some_on r (member_iff.mpr e.1)
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(agree_at ok hi r).mpr e.2.1,(agree_at ok hk r).mpr e.2.2⟩
  · exact ones_at lt

end C1484.Seven.Packed
