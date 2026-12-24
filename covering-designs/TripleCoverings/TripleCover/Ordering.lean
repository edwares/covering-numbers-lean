module

public import TripleCover.Graph
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Canonical order of the thirteen row positions. The cardinalities of
all eight membership classes follow from the seven nonempty intersection
counts. Match each class to its canonical counterpart by a bijection. -/
namespace TripleCover.Marks
open Finset

namespace OrderRows

abbrev Part := Finset (Fin 13)

def tag (X Y Z : Part) (i : Fin 13) : Bool × Bool × Bool :=
  (decide (i ∈ X), decide (i ∈ Y), decide (i ∈ Z))

def cut (A S : Part) (b : Bool) : Part :=
  A.filter fun i => decide (i ∈ S) = b

theorem cut_card {A A' S S' : Part} (b : Bool) (h : A.card = A'.card)
    (h' : (A ∩ S).card = (A' ∩ S').card) :
    (cut A S b).card = (cut A' S' b).card := by
  cases b
  · have he : ∀ U V : Part, cut U V false = U \ V := by
      intro U V
      ext i
      simp [cut]
    rw [he, he, card_sdiff, card_sdiff, inter_comm S A, inter_comm S' A', h, h']
  · have he : ∀ U V : Part, cut U V true = U ∩ V := by
      intro U V
      ext i
      simp [cut]
    rw [he, he, h']

theorem inter_cut (A S V : Part) (b : Bool) : cut A S b ∩ V = cut (A ∩ V) S b := by
  ext i
  simp only [cut, mem_filter, mem_inter, and_right_comm]

theorem fiber_card (X Y Z : Part) (a b c : Bool) :
    Fintype.card { i // tag X Y Z i = (a, b, c) } =
      (cut (cut (cut univ Z c) Y b) X a).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext i
  simp only [cut, mem_filter, mem_univ, true_and, tag, Prod.mk.injEq]
  tauto

theorem matching {X Y Z X' Y' Z' : Part}
    (hx : X.card = X'.card) (hy : Y.card = Y'.card) (hz : Z.card = Z'.card)
    (hxy : (X ∩ Y).card = (X' ∩ Y').card)
    (hxz : (X ∩ Z).card = (X' ∩ Z').card)
    (hyz : (Y ∩ Z).card = (Y' ∩ Z').card)
    (hxyz : (X ∩ Y ∩ Z).card = (X' ∩ Y' ∩ Z').card) :
    ∃ f : Fin 13 ≃ Fin 13, ∀ i, tag X' Y' Z' (f i) = tag X Y Z i := by
  have eq : ∀ u, Fintype.card { i // tag X Y Z i = u } =
      Fintype.card { i // tag X' Y' Z' i = u } := by
    rintro ⟨a, b, c⟩
    rw [fiber_card, fiber_card]
    apply cut_card
    · apply cut_card
      · apply cut_card
        · rfl
        · simpa using hz
      · rw [inter_cut, inter_cut, univ_inter, univ_inter]
        exact cut_card c hy hyz
    · rw [inter_cut, inter_cut, inter_cut, inter_cut, univ_inter, univ_inter]
      apply cut_card
      · exact cut_card c hx hxz
      · rw [inter_cut, inter_cut]
        exact cut_card c hxy hxyz
  let e := fun u => Fintype.equivOfCardEq (eq u)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

def X (h : ℕ) : Part :=
  univ.filter fun i => (if h = 1 then 183 else 303 : ℕ).testBit i.val

def Y (h : ℕ) : Part :=
  univ.filter fun i => (if h = 1 then 347 else 599 : ℕ).testBit i.val

def Z (h : ℕ) : Part :=
  univ.filter fun i => (if h = 1 then 621 else 1179 : ℕ).testBit i.val

/-- Check the two templates, including the multiplicity in each visible row. -/
theorem template {h : ℕ} (hh : h = 1 ∨ h = 2) :
    (X h).card = 6 ∧ (Y h).card = 6 ∧ (Z h).card = 6 ∧
    (X h ∩ Y h).card = 3 ∧ (X h ∩ Z h).card = 3 ∧ (Y h ∩ Z h).card = 3 ∧
    (X h ∩ Y h ∩ Z h).card = h ∧
    (∀ i : Fin 13, (i ∈ X h ∨ i ∈ Y h ∨ i ∈ Z h) ↔ i.val < 9 + h) ∧
    (∀ i : Fin 13, i.val < 9 + h →
      (if i ∈ X h then 1 else 0) + (if i ∈ Y h then 1 else 0) +
        (if i ∈ Z h then 1 else 0) =
          (if i.val < h then 3 else if i.val < 9 - 2*h then 2 else 1)) := by
  rcases hh with rfl | rfl <;> decide +kernel

end OrderRows

variable {m : ℕ} {B : Rows m 13}

theorem count_in_row (T : Marks B) (i : Fin 13) :
    T.markCount i =
      (if i ∈ support B T.x then 1 else 0) +
      (if i ∈ support B T.y then 1 else 0) +
      (if i ∈ support B T.z then 1 else 0) := by
  rw [markCount, inter_comm, ← filter_mem_eq_inter, card_filter, marked]
  rw [sum_insert (by simp [T.xy, T.xz]), sum_insert (by simp [T.yz]), sum_singleton, add_assoc]
  simp only [mem_support]

open OrderRows in
/-- Simultaneously order the three marked supports, retaining all row positions. -/
theorem ordering (T : Marks B) (hB : IsCover B) {h : ℕ}
    (hc : T.common.card = h) (hh : h = 1 ∨ h = 2) :
    ∃ f : Fin 13 ≃ Fin 13,
      (∀ i, f i ∈ T.visible ↔ i.val < 9+h) ∧
      (∀ i, f i ∈ support B T.x ↔ (if h=1 then 183 else 303 : ℕ).testBit i.val = true) ∧
      (∀ i, f i ∈ support B T.y ↔ (if h=1 then 347 else 599 : ℕ).testBit i.val = true) ∧
      (∀ i, f i ∈ support B T.z ↔ (if h=1 then 621 else 1179 : ℕ).testBit i.val = true) ∧
      (∀ i, i.val < 9+h → T.markCount (f i) =
        (if i.val < h then 3 else if i.val < 9-2*h then 2 else 1)) := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,hxyz,hvis,hcnt⟩ := template hh
  obtain ⟨f, hf⟩ := matching (X' := support B T.x) (Y' := support B T.y)
    (Z' := support B T.z)
    (hx.trans (mem_low.mp T.lx).symm) (hy.trans (mem_low.mp T.ly).symm)
    (hz.trans (mem_low.mp T.lz).symm)
    (hxy.trans (low_meetings hB T.lx T.xy).symm)
    (hxz.trans (low_meetings hB T.lx T.xz).symm)
    (hyz.trans (low_meetings hB T.ly T.yz).symm)
    (hxyz.trans hc.symm)
  have he (i : Fin 13) :
      (f i ∈ support B T.x ↔ i ∈ X h) ∧
      (f i ∈ support B T.y ↔ i ∈ Y h) ∧
      (f i ∈ support B T.z ↔ i ∈ Z h) := by
    simpa only [tag, Prod.mk.injEq, decide_eq_decide] using hf i
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [visible, mem_union, mem_union, (he i).1, (he i).2.1, (he i).2.2, or_assoc]
    exact hvis i
  · intro i
    simpa only [X, mem_filter, mem_univ, true_and] using (he i).1
  · intro i
    simpa only [Y, mem_filter, mem_univ, true_and] using (he i).2.1
  · intro i
    simpa only [Z, mem_filter, mem_univ, true_and] using (he i).2.2
  · intro i hi
    simp only [count_in_row, (he i).1, (he i).2.1, (he i).2.2]
    exact hcnt i hi

end TripleCover.Marks
