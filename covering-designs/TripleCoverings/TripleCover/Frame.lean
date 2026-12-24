module
public import TripleCover.Graph
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace TripleCover.Search
open Finset
variable {m h : ℕ} {B : Rows m 13} {T : Marks B}

def a (h : ℕ) : ℕ := if h = 1 then 183 else 303
def b (h : ℕ) : ℕ := if h = 1 then 347 else 599
def c (h : ℕ) : ℕ := if h = 1 then 621 else 1179
def marks (h : ℕ) := [a h,b h,c h]
def num (h i : ℕ) := if i < h then 3 else if i < 9-2*h then 2 else 1

/-- The first 9+h positions label the visible rows. The names of the marks
are immaterial, provided the three indicated six-sets still occur. -/
structure Frame (T : Marks B) (h : ℕ) (p : Pt m → ℕ) where
  f : Fin 13 ≃ Fin 13
  vis : ∀ i, f i ∈ T.visible ↔ i.val < 9+h
  cap : ∀ i, i.val < 9+h → T.markCount (f i) = num h i.val
  lab : ∀ r ∈ marks h, ∃ x ∈ T.marked, ∀ i : Fin 13,
    r.testBit i.val = true ↔ f i ∈ support B x
  col : ∀ u ∈ T.outside, ∀ i : Fin 13, (p u).testBit i.val = true ↔ f i ∈ T.projected u

variable {p : Pt m → ℕ}
namespace Frame
variable (F : Frame T h p)
include F

theorem widths (u : Pt m) (hu : u ∈ T.outside) : (T.projected u).card =
    (univ.filter fun i : Fin 13 => (p u).testBit i.val).card := by
  symm
  exact card_equiv F.f fun i => by simpa only [mem_filter,mem_univ,true_and] using F.col u hu i

theorem mass (hB : IsCover B) (i : ℕ) (hi : i < 9+h) :
    (T.outside.filter fun u => (p u).testBit i).card + num h i = m+1 := by
  have hle : 9+h ≤ 13 := by
    by_contra! hn
    have hall : T.visible = univ := eq_univ_of_forall fun j => by
      obtain ⟨l,rfl⟩ := F.f.surjective j
      exact (F.vis l).mpr (by omega)
    have := T.visible_card hB
    have := (T.common_range hB).2
    rw [hall, card_univ, Fintype.card_fin] at *
    omega
  let j : Fin 13 := ⟨i,by omega⟩
  have hv := (F.vis j).mpr hi
  have eq : (T.outside.filter fun u => (p u).testBit i) = B (F.f j) ∩ T.outside := by
    ext u
    by_cases hu : u ∈ T.outside
    · have e := F.col u hu j
      change (p u).testBit i = true ↔ _ at e
      simp [e, hu, Marks.projected, hv]
    · simp [hu]
  rw [eq, ← show T.markCount (F.f j) = num h i from F.cap j hi]
  exact T.capacity hB _

theorem meet (u : Pt m) (hu : u ∈ T.outside) (v : Pt m) (hv : v ∈ T.outside)
    (w : Pt m) (hw : w ∈ T.outside) (i : Fin 13) (hi : i ∈ T.visible)
    (hiu : u ∈ B i) (hiv : v ∈ B i) (hiw : w ∈ B i) : p u &&& p v &&& p w ≠ 0 := by
  obtain ⟨j,rfl⟩ := F.f.surjective i
  have test : (p u &&& p v &&& p w).testBit j.val = true := by
    simp [Nat.testBit_and, F.col u hu, F.col v hv, F.col w hw, Marks.projected, hi,hiu,hiv,hiw]
  intro e
  simp [e] at test

theorem same (u : Pt m) (hu : u ∈ T.outside) (v : Pt m) (hv : v ∈ T.outside)
    (e : p u = p v) : T.projected u = T.projected v := by
  ext i
  obtain ⟨j,rfl⟩ := F.f.surjective i
  rw [← F.col u hu, ← F.col v hv,e]

theorem adj (hB : IsCover B) (r : ℕ) (hr : r ∈ marks h)
    (u : Pt m) (hu : u ∈ T.outside) (v : Pt m) (hv : v ∈ T.outside) :
    ∃ i : Fin 13, r.testBit i.val = true ∧ (p u).testBit i.val = true ∧ (p v).testBit i.val = true := by
  obtain ⟨x,hx,hxr⟩ := F.lab r hr
  have hnon : (support B x ∩ (support B u ∩ support B v)).Nonempty := by
    by_cases he : u = v
    · subst v
      rw [inter_self]
      apply card_pos.mp
      change 0 < meetings B x u
      rw [low_meetings hB (T.mark_low hx) (fun (e : x = u) => (mem_sdiff.mp hu).2 (e ▸ hx))]
      decide
    exact T.compatible hB hu hv he x hx
  obtain ⟨i,hi⟩ := hnon
  obtain ⟨j,rfl⟩ := F.f.surjective i
  obtain ⟨ha,hd⟩ := mem_inter.mp hi
  have hk := T.support_visible hx ha
  refine ⟨j,(hxr j).mpr ha,(F.col _ hu j).mpr (mem_inter.mpr ⟨hk,(mem_inter.mp hd).1⟩),
    (F.col _ hv j).mpr (mem_inter.mpr ⟨hk,(mem_inter.mp hd).2⟩)⟩
end Frame

/-- Bit-set of possible labels in a branch. -/
def pack : List ℕ → ℕ
| [] => 0
| x::xs => (1 <<< x) ||| pack xs

theorem pack_spec (l : List ℕ) (x : ℕ) : (pack l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    rw [pack,Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := a)]

def Excl (h k : ℕ) : Prop := ∀ {m : ℕ} {B : Rows m 13} (T : Marks B),
  6 ≤ m → IsCover B → T.common.card = h → ∀ p : Pt m → ℕ, Frame T h p →
  (∀ u ∈ T.outside, k.testBit (p u) = true) → False

end TripleCover.Search
