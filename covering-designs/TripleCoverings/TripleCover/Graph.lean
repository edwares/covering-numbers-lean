module

public import TripleCover.Three
public import TripleCover.Separator

@[expose] public section

/-! The visible support graph in Sections 2–3 and an alternative candidate bound.
The graph is defined on the original indices, prior to any relabelling. -/
namespace TripleCover
open Finset

variable {m : ℕ} {B : Rows m 13}

namespace Marks
variable (T : Marks B)

theorem support_visible {a : Pt m} (ha : a ∈ T.marked) : support B a ⊆ T.visible := by
  simp only [marked, mem_insert, mem_singleton] at ha
  intro i hi
  rcases ha with h | h | h <;> subst a <;> simp [visible, hi]

theorem mark_low {a : Pt m} (ha : a ∈ T.marked) : a ∈ low B := by
  simp only [marked, mem_insert, mem_singleton] at ha
  rcases ha with h | h | h
  · exact h.symm ▸ T.lx
  · exact h.symm ▸ T.ly
  · exact h.symm ▸ T.lz

theorem one_mark {a : Pt m} (ha : a ∈ T.marked) (u : Pt m) :
    support B a ∩ T.projected u = support B a ∩ support B u := by
  rw [projected, ← inter_assoc, inter_eq_left.mpr (T.support_visible ha)]

theorem two_marks {a : Pt m} (ha : a ∈ T.marked) (b u : Pt m) :
    support B a ∩ support B b ∩ T.projected u = support B a ∩ support B b ∩ support B u := by
  rw [projected, ← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans (T.support_visible ha))]

/-- For a fourth low point these intersections are themselves case multiplicities. -/
theorem new_triple {a b u : Pt m} (ha : a ∈ T.marked) (hb : b ∈ T.marked) (hab : a ≠ b)
    (hu : u ∈ T.outside) (hl : u ∈ low B) :
    ∃ U : Marks B, support B a ∩ support B b ∩ T.projected u = U.common := by
  refine ⟨⟨a, b, u, T.mark_low ha, T.mark_low hb, hl, hab, ?_, ?_⟩, T.two_marks ha b u⟩
  · exact fun e => (mem_sdiff.mp hu).2 (e ▸ ha)
  · exact fun e => (mem_sdiff.mp hu).2 (e ▸ hb)

/-- The final clause is the additional deletion in the h=2 graph. -/
def Eligible (P : Finset (Fin 13)) : Prop :=
  P ⊆ T.visible ∧
  2 + T.common.card ≤ P.card ∧
  (∀ a ∈ T.marked, (support B a ∩ P).card = 3) ∧
  ∀ a ∈ T.marked, ∀ b ∈ T.marked, a ≠ b →
    (support B a ∩ support B b ∩ P).Nonempty ∧
    (T.common.card = 2 → P.card = 4 → (support B a ∩ support B b ∩ P).card ≠ 3)

theorem eligible (hm : 6 ≤ m) (hB : IsCover B) {u : Pt m} (hu : u ∈ T.outside) :
    T.Eligible (T.projected u) := by
  refine ⟨inter_subset_left, T.projected_bound hm hB u, ?_, ?_⟩
  · intro a ha
    rw [T.one_mark ha]
    exact low_meetings hB (T.mark_low ha) (fun e => (mem_sdiff.mp hu).2 (e ▸ ha))
  · intro a ha b hb hab
    constructor
    · rw [T.two_marks ha]
      obtain ⟨i, hi⟩ := hB.covers a b u hab
        (fun e => (mem_sdiff.mp hu).2 (e ▸ ha)) (fun e => (mem_sdiff.mp hu).2 (e ▸ hb))
      exact ⟨i, by simp [hi]⟩
    · intro hc hp
      have hl : u ∈ low B := by
        have ht := T.split_rows (support B u)
        have hr := card_le_card (inter_subset_left :
          T.residual ∩ support B u ⊆ T.residual)
        rw [T.residual_card hB] at hr
        change (T.projected u).card + _ = degree B u at ht
        have hd := degree_bound (by omega) hB u
        exact mem_low.mpr (by omega)
      obtain ⟨U, hU⟩ := T.new_triple ha hb hab hu hl
      rw [hU]
      exact no_three hm B hB U

def Adjacent (P Q : Finset (Fin 13)) : Prop :=
  P ≠ Q ∧ ∀ a ∈ T.marked, (support B a ∩ (P ∩ Q)).Nonempty

def realized : Finset (Finset (Fin 13)) := T.outside.image T.projected

theorem clique (hm : 6 ≤ m) (hB : IsCover B) :
    (∀ P ∈ T.realized, T.Eligible P) ∧
    (∀ P ∈ T.realized, ∀ Q ∈ T.realized, P ≠ Q → T.Adjacent P Q) := by
  constructor
  · intro P hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    exact T.eligible hm hB hu
  · intro P hp Q hq hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    refine ⟨hne, ?_⟩
    intro a ha
    obtain ⟨i, hi⟩ := T.compatible hB hu hv (fun e => hne (congrArg _ e)) a ha
    obtain ⟨hia, hiuv⟩ := mem_inter.mp hi
    obtain ⟨hiu, hiv⟩ := mem_inter.mp hiuv
    have hvis := T.support_visible ha hia
    exact ⟨i, mem_inter.mpr ⟨hia, mem_inter.mpr
      ⟨mem_inter.mpr ⟨hvis, hiu⟩, mem_inter.mpr ⟨hvis, hiv⟩⟩⟩⟩

/-- The tests for a possible additional low point once h=1 and h=3 are excluded. -/
def Candidate (P : Finset (Fin 13)) : Prop :=
  P.card ≤ 6 ∧ ∀ a ∈ T.marked, ∀ b ∈ T.marked, a ≠ b →
    (support B a ∩ support B b ∩ P).card = 2

theorem candidate_of_low (hm : 6 ≤ m) (hB : IsCover B) (h1 : NoCase m 1)
    {u : Pt m} (hu : u ∈ T.outside) (hl : u ∈ low B) : T.Candidate (T.projected u) := by
  refine ⟨(card_le_card inter_subset_right).trans (mem_low.mp hl).le, ?_⟩
  intro a ha b hb hab
  obtain ⟨U, hU⟩ := T.new_triple ha hb hab hu hl
  rw [hU]
  have hn1 : U.common.card ≠ 1 := h1 B hB U
  have hn3 : U.common.card ≠ 3 := no_three hm B hB U
  have := U.common_range hB
  omega

/-- The finite uniqueness check on the surviving clique forces ℓ ≤ 4, hence m ≤ 10. -/
theorem bound_of_unique (hm : 6 ≤ m) (hB : IsCover B) (h1 : NoCase m 1)
    (hc : T.common.card = 2)
    (uniq : ∀ P ∈ T.realized, ∀ Q ∈ T.realized, T.Candidate P → T.Candidate Q → P = Q) :
    (low B).card ≤ 4 ∧ m ≤ 10 := by
  have one : (low B \ T.marked).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hlu, hnu⟩ := mem_sdiff.mp hu
    obtain ⟨hlv, hnv⟩ := mem_sdiff.mp hv
    have hou : u ∈ T.outside := mem_sdiff.mpr ⟨mem_univ _, hnu⟩
    have hov : v ∈ T.outside := mem_sdiff.mpr ⟨mem_univ _, hnv⟩
    have heq := uniq _ (mem_image_of_mem T.projected hou) _ (mem_image_of_mem T.projected hov)
      (T.candidate_of_low hm hB h1 hou hlu) (T.candidate_of_low hm hB h1 hov hlv)
    have hs : T.projected u ⊆ support B u ∩ support B v := by
      apply subset_inter inter_subset_right
      change T.projected u ⊆ support B v
      rw [heq]
      exact inter_subset_right
    by_contra hne
    have hsize := (card_le_card hs).trans (low_meetings hB hlu hne).le
    have hmin := T.projected_bound hm hB u
    omega
  have hs := card_sdiff_add_card_inter (low B) T.marked
  have hsmall := (card_le_card (inter_subset_right : low B ∩ T.marked ⊆ T.marked)).trans
    T.marked_card.le
  have hlow := thirteen_low hm hB
  omega

end Marks
end TripleCover
