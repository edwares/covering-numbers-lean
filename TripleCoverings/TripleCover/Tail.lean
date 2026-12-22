module

public import TripleCover.Three
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! An unconditional tail bound by projecting all other low points onto a
single low point. The only case exclusion used here is h=3. -/
namespace TripleCover
open Finset
variable {m b : ℕ}

/-- At most ten pairwise intersecting triples can lie inside a six-set.
The family and its complements occupy disjoint parts of the 20 triples. -/
theorem ten_triples {α : Type} [DecidableEq α] {S : Finset α} {F : Finset (Finset α)}
    (hs : S.card = 6) (hf : ∀ P ∈ F, P ⊆ S ∧ P.card = 3)
    (hi : ∀ P ∈ F, ∀ Q ∈ F, (P ∩ Q).Nonempty) : F.card ≤ 10 := by
  let f := fun P : Finset α => S \ P
  have inj : Set.InjOn f ↑F := by
    intro P hp Q hq he
    have h := congrArg f he
    change S \ (S \ P) = S \ (S \ Q) at h
    rwa [Finset.sdiff_sdiff_eq_self (hf P hp).1, Finset.sdiff_sdiff_eq_self (hf Q hq).1] at h
  have disj : Disjoint F (F.image f) := by
    apply disjoint_left.mpr
    intro P hp h
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp h
    obtain ⟨i, hi⟩ := hi (f Q) hp Q hq
    obtain ⟨hfq, hq⟩ := mem_inter.mp hi
    exact (mem_sdiff.mp hfq).2 hq
  have sub : F ∪ F.image f ⊆ S.powersetCard 3 := by
    intro P hp
    apply mem_powersetCard.mpr
    rcases mem_union.mp hp with hp | hp
    · exact hf P hp
    · obtain ⟨Q, hq, rfl⟩ := mem_image.mp hp
      exact ⟨sdiff_subset, by unfold f; rw [card_sdiff_of_subset (hf Q hq).1, hs, (hf Q hq).2]⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint disj, card_image_of_injOn inj, card_powersetCard, hs,
    show Nat.choose 6 3 = 20 by decide] at bound
  omega

theorem at_most_eleven_low (hm : 6 ≤ m) {B : Rows m 13} (hB : IsCover B) :
    (low B).card ≤ 11 := by
  by_contra! many
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (low B).card by omega)
  let L := (low B).erase x
  let S := support B x
  let f := fun y => S ∩ support B y
  have triple : ∀ y ∈ L, (f y).card = 3 :=
    fun _ hy => low_meetings hB hx (mem_erase.mp hy).1.symm
  have inj : Set.InjOn f ↑L := by
    intro y hy z hz he
    by_contra hne
    obtain ⟨hyx, hyl⟩ := mem_erase.mp hy
    obtain ⟨hzx, hzl⟩ := mem_erase.mp hz
    let T : Marks B := ⟨x, y, z, hx, hyl, hzl, hyx.symm, hzx.symm, hne⟩
    apply no_three hm B hB T
    change (f y ∩ support B z).card = 3
    rw [he, inter_eq_left.mpr (show f z ⊆ support B z from inter_subset_right)]
    exact triple z hz
  have hf : ∀ P ∈ L.image f, P ⊆ S ∧ P.card = 3 := by
    intro P hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    exact ⟨inter_subset_left, triple y hy⟩
  have hi : ∀ P ∈ L.image f, ∀ Q ∈ L.image f, (P ∩ Q).Nonempty := by
    intro P hp Q hq
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
    by_cases he : y = z
    · rw [he, inter_self]
      exact card_pos.mp (by rw [triple z hz]; decide)
    obtain ⟨i, hi⟩ := hB.covers x y z (mem_erase.mp hy).1.symm (mem_erase.mp hz).1.symm he
    exact ⟨i, by simp [f, S, hi]⟩
  have count := ten_triples (mem_low.mp hx) hf hi
  rw [card_image_of_injOn inj, show L = (low B).erase x by rfl, card_erase_of_mem hx] at count
  omega

theorem lower14_tail (hm : 18 ≤ m) (h : Achievable m b) : 14 ≤ b := by
  have h6 : 6 ≤ m := by omega
  have hb : 12 ≤ b := by
    obtain ⟨B, hB⟩ := h
    exact twelve_le h6 hB
  have forbid : ¬ Achievable m 13 := by
    rintro ⟨B, hB⟩
    have := at_most_eleven_low h6 hB
    have := thirteen_low h6 hB
    omega
  by_contra! lt
  have cases : b = 12 ∨ b = 13 := by omega
  rcases cases with rfl | rfl
  · obtain ⟨B, hB, _⟩ := twelve_forces_four h6 h
    exact forbid ⟨B, hB⟩
  · exact forbid h
end TripleCover
