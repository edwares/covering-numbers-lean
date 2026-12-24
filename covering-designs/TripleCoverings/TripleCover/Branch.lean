module
public import TripleCover.Frame
@[expose] public section
namespace TripleCover.Search
open Finset
variable {m h : ℕ} {B : Rows m 13} {T : Marks B} {p : Pt m → ℕ}

/-- List entries are the old row numbers in the new order. -/
def pos (s : List ℕ) (i : Fin 13) := Fin.ofNat 13 (s[i.val]?.getD 0)

abbrev Legal (h : ℕ) (s : List ℕ) :=
  s.length = 13 ∧
  (∀ i j : Fin 13, pos s i = pos s j → i = j) ∧
  (∀ i : Fin 13, ((pos s i).val < 9+h ↔ i.val < 9+h) ∧ num h (pos s i).val = num h i.val) ∧
  (∀ r ∈ marks h, ∃ t ∈ marks h, ∀ i : Fin 13,
     r.testBit i.val = t.testBit (pos s i).val)

def move : List ℕ → ℕ → ℕ
| [], _ => 0
| j::s, x => (move s x <<< 1) ||| (if x.testBit (j%13) then 1 else 0)

theorem move_spec (s : List ℕ) (x i : ℕ) (hi : i < s.length) :
    (move s x).testBit i = x.testBit (s[i]?.getD 0 % 13) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons j s ih =>
    cases i with
    | zero =>
      rw [move, Nat.testBit_or, Nat.testBit_shiftLeft]
      cases e : x.testBit (j%13) <;> simp [e]
    | succ i =>
      rw [move, Nat.testBit_or, Nat.testBit_shiftLeft]
      have e : (if x.testBit (j%13) then (1:ℕ) else 0).testBit (i+1) = false := by
        split <;> simp [Nat.testBit_succ]
      simp only [e, Bool.or_false, Nat.succ_sub_one, List.getElem?_cons_succ]
      have := ih i (by simpa using hi)
      simp [this]

noncomputable def Frame.rotate (F : Frame T h p) {s : List ℕ} (hs : Legal h s) :
    Frame T h (fun u => move s (p u)) where
  f := (Equiv.ofBijective (pos s) (by
    have inj : Function.Injective (pos s) := fun i j => hs.2.1 i j
    exact ⟨inj,Finite.surjective_of_injective inj⟩)).trans F.f
  vis := fun i => (F.vis (pos s i)).trans (hs.2.2.1 i).1
  cap := fun i hi => (F.cap (pos s i) ((hs.2.2.1 i).1.mpr hi)).trans (hs.2.2.1 i).2
  lab := by
    intro r hr
    obtain ⟨t,ht,he⟩ := hs.2.2.2 r hr
    obtain ⟨x,hx,hx'⟩ := F.lab t ht
    refine ⟨x,hx,fun i => ?_⟩
    rw [he i]
    exact hx' (pos s i)
  col := by
    intro u hu i
    rw [move_spec _ _ _ (by rw [hs.1]; exact i.isLt)]
    exact F.col u hu (pos s i)

/-- At a cut, two classes cannot both occur. Each child may use a different
certified relabelling of the rows, or admit extra unused possibilities. -/
def splitCheck (D : List ℕ) (r t : ℕ) (s q : List ℕ) (L R : ℕ) : Bool :=
  D.all fun x =>
    ((x &&& r == t) || L.testBit (move s x)) &&
    ((x &&& t == 0) || R.testBit (move q x))

theorem branch {L R : ℕ} {s q : List ℕ} (left : Excl h L) (right : Excl h R)
    (hs : Legal h s) (hq : Legal h q) (D : List ℕ) (r t : ℕ)
    (hr : r ∈ marks h) (ok : splitCheck D r t s q L R = true) : Excl h (pack D) := by
  intro m B T hm hB hc p F cover
  have chk := List.all_eq_true.mp ok
  by_cases hex : ∃ u ∈ T.outside, p u &&& r = t
  · obtain ⟨u,hu,he⟩ := hex
    apply right T hm hB hc _ (F.rotate hq)
    intro v hv
    have hy := (Bool.and_eq_true _ _).mp (chk (p v) ((pack_spec _ _).mp (cover v hv)))
    apply (Bool.or_eq_true _ _).mp hy.2 |>.resolve_left
    intro hh
    have hz : p v &&& t = 0 := beq_iff_eq.mp hh
    obtain ⟨i,hri,hiu,hiv⟩ := F.adj hB r hr u hu v hv
    have ht : (p v &&& t).testBit i.val = true := by
      rw [← he]
      simp [Nat.testBit_and,hri,hiu,hiv]
    simp [hz] at ht
  · apply left T hm hB hc _ (F.rotate hs)
    intro u hu
    have hy := (Bool.and_eq_true _ _).mp (chk (p u) ((pack_spec _ _).mp (cover u hu)))
    exact ((Bool.or_eq_true _ _).mp hy.1).resolve_left
      (fun e => hex ⟨u,hu,beq_iff_eq.mp e⟩)

end TripleCover.Search
