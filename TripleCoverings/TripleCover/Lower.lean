module

public import TripleCover.Counting

@[expose] public section

/-! Section 1. The only conditional input is the thirteen-row structural claim. -/
namespace TripleCover
open Finset

variable {m b : ℕ} {B : Rows m b}

/-- Prepend a copy of one indexed row. -/
def duplicate (B : Rows m b) (i : Fin b) : Rows m (b + 1) :=
  Fin.cons (B i) B

theorem duplicate_cover (hB : IsCover B) (i : Fin b) : IsCover (duplicate B i) := by
  constructor
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [duplicate] using hB.size i
    · simpa [duplicate] using hB.size k
  · intro x y z hxy hxz hyz
    obtain ⟨j, hj⟩ := hB.covers x y z hxy hxz hyz
    exact ⟨j.succ, by simpa [duplicate] using hj⟩

theorem omitted_stay_low (B : Rows m b) (i : Fin b) :
    low B \ B i ⊆ low (duplicate B i) := by
  intro x hx
  obtain ⟨hl, hn⟩ := mem_sdiff.mp hx
  rw [mem_low, degree, support, card_filter, Fin.sum_univ_succ]
  simpa only [duplicate, Fin.cons_zero, Fin.cons_succ, ite_eq_right hn, zero_add, degree, support, card_filter] using (mem_low.mp hl)

/-- With twelve rows, one row must miss at least four low points. -/
theorem many_omitted (hm : 6 ≤ m) {B : Rows m 12} (hB : IsCover B) :
    ∃ i, 4 ≤ (low B \ B i).card := by
  have hlow := low_bound (by omega) hB
  have fixed : ∀ x ∈ low B, degree B x = 6 := fun _ hx => mem_low.mp hx
  have hcount := sum_degree B (low B)
  rw [sum_congr rfl fixed, sum_const, smul_eq_mul] at hcount
  by_contra! hlt
  have h : ∀ i ∈ univ, (low B).card ≤ 3 + (B i ∩ low B).card := by
    intro i _
    have hs := card_sdiff_add_card_inter (low B) (B i)
    rw [inter_comm] at hs
    have hi := hlt i
    omega
  have hs := sum_le_sum h
  rw [sum_add_distrib, ← hcount, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_univ, Fintype.card_fin] at hs
  omega

/-- A twelve-row cover produces a counterexample to the structural claim. -/
theorem twelve_forces_four (hm : 6 ≤ m) (h : Achievable m 12) :
    ∃ B : Rows m 13, IsCover B ∧ 4 ≤ (low B).card := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨i, hi⟩ := many_omitted hm hB
  exact ⟨duplicate B i, duplicate_cover hB i, hi.trans (card_le_card (omitted_stay_low B i))⟩

theorem thirteen_low (hm : 6 ≤ m) {B : Rows m 13} (hB : IsCover B) :
    m ≤ 6 + (low B).card := by
  have := low_bound (by omega) hB
  omega

/-- The piecewise lower bound follows from exactly the structural claim at m. -/
theorem lower (hm : 6 ≤ m) (hf : FewLow m) (h : Achievable m b) :
    (if m ≤ 8 then 13 else 14) ≤ b := by
  have hb : 12 ≤ b := by
    obtain ⟨B, hB⟩ := h
    exact twelve_le hm hB
  have ne : b ≠ 12 := by
    rintro rfl
    obtain ⟨B, hB, h4⟩ := twelve_forces_four hm h
    have := hf B hB
    omega
  split
  · omega
  · by_contra! hlt
    have heq : b = 13 := by omega
    subst b
    obtain ⟨B, hB⟩ := h
    have := thirteen_low hm hB
    have := hf B hB
    omega

end TripleCover
