module
public import LeapsInBounds.Proofs.CoveringDesignTen.Data

/-!
Order the three different final blocks by their numbers a < b < c.
Rank their choice by a + choose(b,2) + choose(c,3). A column of 56
bits now expands to only 27,720 bits. The two recursive steps append
the choices with one prescribed largest index.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

def triples : Nat → Nat
  | 0 => 0
  | n+1 => triples n + pairs n

def duo (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => duo w n ||| ((if w.testBit n then 2^n-1 else w &&& (2^n-1)) <<< pairs n)

def group (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => group w n ||| ((if w.testBit n then 2^(pairs n)-1 else duo w n) <<< triples n)

theorem rank2 {a b n : Nat} (hab : a < b) (hb : b < n) : a + pairs b < pairs n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pairs]
    by_cases h : b = n
    · subst b; omega
    exact (ih (by omega)).trans_le (by omega)

theorem rank3 {a b c n : Nat} (hab : a < b) (hbc : b < c) (hc : c < n) :
    a + pairs b + triples c < triples n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [triples]
    by_cases h : c = n
    · subst c; have := rank2 hab hbc; omega
    exact (ih (by omega)).trans_le (by omega)

theorem duo_on {a b n w : Nat} (hab : a < b) (hb : b < n) (h : On w a ∨ On w b) :
    On (duo w n) (a + pairs b) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [duo,On,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : b = n
    · subst n
      right
      rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel]
      split
      · simp [Nat.testBit_two_pow_sub_one,hab]
      · rename_i no
        simp [hab,show w.testBit a = true from h.resolve_right no]
    · left; exact ih (by omega)

theorem group_on {a b c n w : Nat} (hab : a < b) (hbc : b < c) (hc : c < n)
    (h : On w a ∨ On w b ∨ On w c) : On (group w n) (a + pairs b + triples c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [group,On,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : c = n
    · subst n
      right
      rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel]
      split
      · simp [Nat.testBit_two_pow_sub_one,rank2 hab hbc]
      · rename_i no
        exact Bool.and_eq_true_iff.mpr ⟨by simp,duo_on hab hbc (or_assoc.mpr h |>.resolve_right no)⟩
    · left; exact ih (by omega)

def compact := columns.map fun w => group w 56
def rejected (x y : Nat) : Bool := screen compact (x &&& y) (2^27720-1) == 0
def passed (x : Nat) := candidates.all (rejected x)

end LeapsInBounds.Proofs.CoveringDesignTen
