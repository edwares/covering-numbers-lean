module

public import Solution
public import LeapsInBounds.Statements.CoveringDesign

public section

/-- The lower half of the exact result, with the covering hypotheses grouped
as in Leaps in Bounds. Only Mathlib definitions occur in the statement. -/
theorem C1484.leaps_lower24 :
    ∀ B : Finset (Finset (Fin 14)),
      ((∀ b ∈ B, b.card = 8) ∧
        (∀ T : Finset (Fin 14), T.card = 4 → ∃ b ∈ B, T ⊆ b)) →
      24 ≤ B.card :=
  fun B h => _root_.covering_14_8_4.1 B h.1 h.2

/-- This is a definitional match, including the placement of the conjunction. -/
example : LeapsInBounds.CoveringDesign.LowerBound 14 8 4 24 ↔
    (∀ B : Finset (Finset (Fin 14)),
      ((∀ b ∈ B, b.card = 8) ∧
        (∀ T : Finset (Fin 14), T.card = 4 → ∃ b ∈ B, T ⊆ b)) →
      24 ≤ B.card) := Iff.rfl
