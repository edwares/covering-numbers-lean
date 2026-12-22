module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.BooleanAlgebra

@[expose] public section

/-! Ordered rows may coincide. Each row is a set of points with no repetition.
The original block size is k = m + 1. -/

namespace TripleCover

abbrev Pt (m : ℕ) := Fin (2 * m + 1)
abbrev Rows (m b : ℕ) := Fin b → Finset (Pt m)

structure IsCover {m b : ℕ} (B : Rows m b) : Prop where
  size : ∀ i, (B i).card = m + 1
  covers : ∀ x y z : Pt m, x ≠ y → x ≠ z → y ≠ z → ∃ i, x ∈ B i ∧ y ∈ B i ∧ z ∈ B i

def Achievable (m b : ℕ) : Prop := ∃ B : Rows m b, IsCover B

variable {m b : ℕ}

open Finset

def support (B : Rows m b) (x : Pt m) : Finset (Fin b) := univ.filter fun i => x ∈ B i

def degree (B : Rows m b) (x : Pt m) : ℕ := (support B x).card

def meetings (B : Rows m b) (x y : Pt m) : ℕ := (support B x ∩ support B y).card

def low (B : Rows m b) : Finset (Pt m) := univ.filter fun x => degree B x = 6

/-- The structural claim in Section 1, with repeated rows allowed. -/
def FewLow (m : ℕ) : Prop := ∀ B : Rows m 13, IsCover B → (low B).card ≤ 2

@[simp] theorem mem_support {B : Rows m b} {x : Pt m} {i : Fin b} :
    i ∈ support B x ↔ x ∈ B i := by simp [support]

@[simp] theorem mem_low {B : Rows m b} {x : Pt m} :
    x ∈ low B ↔ degree B x = 6 := by simp [low]

end TripleCover
