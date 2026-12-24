module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

public section

/-- A family of nine-element subsets of a seventeen-element point set covering
each four-element subset has at least 28 members. Some such family has exactly 28.
The two clauses express the lower bound and its attainment, respectively. -/
theorem covering_17_9_4 :
    (∀ B : Finset (Finset (Fin 17)),
      (∀ b ∈ B, b.card = 9) →
      (∀ T : Finset (Fin 17), T.card = 4 → ∃ b ∈ B, T ⊆ b) →
      28 ≤ B.card) ∧
    (∃ B : Finset (Finset (Fin 17)),
      (∀ b ∈ B, b.card = 9) ∧
      (∀ T : Finset (Fin 17), T.card = 4 → ∃ b ∈ B, T ⊆ b) ∧
      B.card = 28) := by
  sorry
