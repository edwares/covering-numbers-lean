module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

public section

/-- Every family of eight-element subsets of a fourteen-element set
covering all its four-element subsets has at least 24 blocks.
There is such a family with exactly 24 blocks. -/
theorem covering_14_8_4 :
    (∀ B : Finset (Finset (Fin 14)),
      (∀ b ∈ B, b.card = 8) →
      (∀ T : Finset (Fin 14), T.card = 4 → ∃ b ∈ B, T ⊆ b) →
      24 ≤ B.card) ∧
    (∃ B : Finset (Finset (Fin 14)),
      (∀ b ∈ B, b.card = 8) ∧
      (∀ T : Finset (Fin 14), T.card = 4 → ∃ b ∈ B, T ⊆ b) ∧
      B.card = 24) := by
  sorry
