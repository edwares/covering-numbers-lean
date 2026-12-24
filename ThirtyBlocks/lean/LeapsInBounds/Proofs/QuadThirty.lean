module
public import LeapsInBounds.Proofs.QuadBounds
public import LeapsInBounds.Proofs.QuadHeavy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! The full family and six specializations, using the archived covering
    predicates, constructions and capacity lemmas. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadThirty
open Finset LeapsInBounds.CoveringDesign QuadLower QuadLinks QuadFamily QuadAlign QuadShort QuadTrace

variable {A : Rows} {u w : Fin 33} {n : ℕ}

theorem restricted (A : Rows) (u w : Fin 33) (p : Fin n → Fin 33) :
    common (traces A u p) (traces A w p) = fun i => link A u w ∩ link A u (p i) := by
  funext i
  rw [commonEq]
  ext; simp only [link,mem_inter]; grind

theorem profile (models : Models A 4) (hu : u ∈ low A) (ne : w ≠ u) : Local A u w := by
  have m := models u hu
  have hw : w ∈ univ.erase u := mem_erase.mpr ⟨ne,mem_univ _⟩
  have count : (partners A u w).card + 1 = multiplicity (univ.erase u) (link A u) w := by
    have h : w ∈ cell A u w := memCell.mpr ⟨ne,rfl⟩
    exact card_erase_add_one h
  have l := maxMass m.b hw
  rw [m.n] at l
  by_cases light : (partners A u w).card < 3
  · refine Or.inl ⟨light,?_⟩
    intro p hp out
    rw [restricted]
    exact QuadPeak.light (x := w) (p := p) m hw (by omega) hp (fun i => mem_erase.mpr
      ⟨(out i).2,mem_erase.mpr ⟨(out i).1,mem_univ _⟩⟩)
  refine Or.inr ⟨by omega,?_⟩
  intro p hp out avoid
  rw [restricted]
  refine QuadHeavy.heavy (x := w) (p := p) m (mem_filter.mpr ⟨hw,by omega⟩) hp ?_
  intro i
  exact ⟨mem_erase.mpr ⟨(out i).1,mem_univ _⟩,fun e =>
    avoid i (inPartners.mpr ⟨(out i).2,(out i).1,e⟩)⟩

theorem profiles (models : Models A 4) : Profiles A :=
  fun _ hu _ _ ne => profile models hu ne

theorem lower (k : ℕ) (hk : 16 ≤ k) : LowerBound (2*k-1) k 4 30 :=
  QuadShort.reduce QuadTable.localTests k hk (fun _ _ _ models => profiles models)

theorem lower29 (k : ℕ) (hk : 10 ≤ k) : LowerBound (2*k-1) k 4 29 :=
  QuadBounds.lower29 k hk

theorem exactFamily (k : ℕ) (hk : 16 ≤ k)
    (hr : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 5 ∨ k % 8 = 7) :
    LowerBound (2*k-1) k 4 30 ∧ UpperBound (2*k-1) k 4 30 := by
  by_cases e : k = 17
  · subst k
    exact ⟨lower 17 (by decide), QuadPlanes.upper_33_17_4⟩
  exact QuadBounds.exactExcept17 k hk e hr

theorem lower_33_17_4 : LowerBound 33 17 4 30 := lower 17 (by decide)
theorem exact_33_17_4 : LowerBound 33 17 4 30 ∧ UpperBound 33 17 4 30 :=
  ⟨lower_33_17_4, QuadPlanes.upper_33_17_4⟩

theorem lower_41_21_4 : LowerBound 41 21 4 30 := lower 21 (by decide)
theorem exact_41_21_4 : LowerBound 41 21 4 30 ∧ UpperBound 41 21 4 30 :=
  ⟨lower_41_21_4, QuadPlanes.upper_41_21_4⟩

theorem lower_49_25_4 : LowerBound 49 25 4 30 := lower 25 (by decide)
theorem exact_49_25_4 : LowerBound 49 25 4 30 ∧ UpperBound 49 25 4 30 :=
  ⟨lower_49_25_4, QuadPlanes.upper_49_25_4⟩

theorem lower_57_29_4 : LowerBound 57 29 4 30 := lower 29 (by decide)
theorem exact_57_29_4 : LowerBound 57 29 4 30 ∧ UpperBound 57 29 4 30 :=
  ⟨lower_57_29_4, QuadPlanes.upper_57_29_4⟩

theorem lower_65_33_4 : LowerBound 65 33 4 30 := lower 33 (by decide)
theorem exact_65_33_4 : LowerBound 65 33 4 30 ∧ UpperBound 65 33 4 30 :=
  ⟨lower_65_33_4, QuadPlanes.upper_65_33_4⟩

theorem lower_73_37_4 : LowerBound 73 37 4 30 := lower 37 (by decide)
theorem exact_73_37_4 : LowerBound 73 37 4 30 ∧ UpperBound 73 37 4 30 :=
  ⟨lower_73_37_4, QuadPlanes.upper_73_37_4⟩

end LeapsInBounds.Proofs.QuadThirty
