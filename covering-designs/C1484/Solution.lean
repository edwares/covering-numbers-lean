module

public import Exact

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
  obtain ⟨lower, B, hB, count⟩ := C1484.covering_14_8_4
  exact ⟨fun F size covers => lower F ⟨size, covers⟩, B, hB.1, hB.2, count⟩
