import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
namespace Referee

-- No project imports, predicates or notation. Spell inclusion out elementwise.
def covers (v k t : Nat) (F : Finset (Finset (Fin v))) : Prop :=
  (∀ B, B ∈ F → B.card = k) ∧
  ∀ S : Finset (Fin v), S.card = t →
    ∃ B, B ∈ F ∧ ∀ i : Fin v, i ∈ S → i ∈ B

def lo (v k t n : Nat) : Prop :=
  ∀ F, covers v k t F → n ≤ F.card

def hi (v k t n : Nat) : Prop :=
  ∃ F, covers v k t F ∧ F.card ≤ n

def both (v k : Nat) := lo v k 4 30 ∧ hi v k 4 30

def want30 := ∀ k : Nat, 16 ≤ k → lo (2*k-1) k 4 30
def want29 := ∀ k : Nat, 10 ≤ k → lo (2*k-1) k 4 29
def wanted := ∀ k : Nat, 16 ≤ k →
  (k%8 = 0 ∨ k%8 = 1 ∨ k%8 = 5 ∨ k%8 = 7) → both (2*k-1) k
end Referee
