module

public import LeapsInBounds.Proofs.CoveringDesignMoments
public import Mathlib.Data.Finset.Powerset

/-!
A list of bit masks represents constraints on a finite set of choices.
Only masks whose corresponding bit in the demand is set are imposed.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
abbrev On (v i : Nat) := v.testBit i = true

def get {α : Type} [Inhabited α] (l : List α) (i : Nat) := l[i]?.getD default

theorem get_mem {α : Type} [Inhabited α] {l : List α} {i : Nat} (h : i < l.length) :
    get l i ∈ l := by simp [get,h]

theorem mem_get {α : Type} [Inhabited α] {l : List α} {a : α} (h : a ∈ l) :
    ∃ i, i < l.length ∧ get l i = a := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by simp [get,hi]⟩

def screen : List Nat → Nat → Nat → Nat
  | [], _, a => a
  | h::r, m, a => if a == 0 then 0 else screen r (m >>> 1) (if m.testBit 0 then a &&& h else a)

theorem screen_on {l : List Nat} {m a i : Nat} (ha : On a i)
    (ok : ∀ j, j < l.length → On m j → On (get l j) i) : On (screen l m a) i := by
  induction l generalizing m a with
  | nil => exact ha
  | cons h r ih =>
    have ne : a ≠ 0 := by rintro rfl; simp [On] at ha
    rw [screen,ite_eq_right (by simpa using ne)]
    apply ih
    · split
      · rename_i hm
        have hh := ok 0 (by simp) hm
        simp only [On,Nat.testBit_and,Bool.and_eq_true]
        exact ⟨ha,hh⟩
      · exact ha
    · intro j hj hp
      apply ok (j+1) (by simpa)
      simpa only [On,Nat.testBit_shiftRight,Nat.add_comm 1] using hp

/-- Concatenate n copies of a word or n constant runs of a given width. -/
def repeatWord (w s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => w ||| (repeatWord w s n <<< s)

def spread (w s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => spread w s n ||| (if w.testBit n then ((2^s-1) <<< (n*s)) else 0)

theorem rep_on {w s n i j : Nat} (hw : On w i) (hj : j < n) :
    On (repeatWord w s n) (i + j*s) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [repeatWord]
    simp only [On,Nat.testBit_or,Bool.or_eq_true]
    cases j with
    | zero => left; simpa
    | succ j =>
      right
      rw [Nat.succ_mul,Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega, by rw [show i + (j*s+s) - s = i+j*s by omega]; exact ih (by omega)⟩

theorem spread_on {w s n i j : Nat} (hw : On w j) (hi : i < s) (hj : j < n) :
    On (spread w s n) (i + j*s) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [spread,On,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : j = n
    · subst j
      right
      simp [show w.testBit n = true from hw, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one,hi]
    · left; exact ih (by omega)

end LeapsInBounds.Proofs.CoveringDesignTen
