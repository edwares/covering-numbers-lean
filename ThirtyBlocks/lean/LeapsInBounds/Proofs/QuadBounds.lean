module
public import LeapsInBounds.Proofs.QuadLocal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Family bounds without the remaining marked-link case at k = 17. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadBounds
open Finset LeapsInBounds.CoveringDesign QuadLinks QuadLower QuadTable QuadShort

theorem lower29 (k : ℕ) (hk : 10 ≤ k) : LowerBound (2*k-1) k 4 29 :=
  QuadShort.lower29 localTests k hk

theorem restrictLow {v k : ℕ} {B : Finset (Finset (Fin v))}
    (hv : v+1 = 2*k) (hk : 10 ≤ k) (t : k ≤ 34) (hB : IsCovering v k 4 B)
    (hb : B.card ≤ 29) (ne : (low B).Nonempty) :
    (∃ q, k = 4*q+1 ∧ Models B q) ∧ (low B).card ≤ 5 := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨q,e,m⟩ := models localTests hv hk t hB hx
  exact ⟨⟨q,e,m⟩,limit hv hk hB hb m (by omega) hx⟩

theorem lowerExcept17 (k : ℕ) (hk : 16 ≤ k) (ne : k ≠ 17) :
    LowerBound (2*k-1) k 4 30 := by
  by_cases t : 35 ≤ k
  · exact QuadFrame.lower35 k t
  intro B hB
  by_contra short
  have hv : 2*k-1+1 = 2*k := by omega
  have s := many hv (by omega) hB
  have a := Nat.mul_le_mul_right k (show B.card ≤ 29 by omega)
  obtain ⟨⟨q,e,_⟩,l⟩ := restrictLow hv (by omega) (by omega) hB (by omega)
    (card_pos.mp (by omega))
  omega

theorem lower18 (k : ℕ) (hk : 18 ≤ k) : LowerBound (2*k-1) k 4 30 :=
  lowerExcept17 k (by omega) (by omega)

theorem lower16 : LowerBound 31 16 4 30 := lowerExcept17 16 (by decide) (by decide)

theorem exactExcept17 (k : ℕ) (hk : 16 ≤ k) (ne : k ≠ 17)
    (hr : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 5 ∨ k % 8 = 7) :
    LowerBound (2*k-1) k 4 30 ∧ UpperBound (2*k-1) k 4 30 := by
  by_cases ht : 35 ≤ k
  · exact QuadFrame.exact35 k ht hr
  refine ⟨lowerExcept17 k hk ne,?_⟩
  have e : k = 16 ∨ k = 21 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 29 ∨ k = 31 ∨ k = 32 ∨ k = 33 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact QuadPlanes.series15 0
  · exact QuadPlanes.series9 1
  · exact QuadPlanes.series13 1
  · exact QuadPlanes.series15 1
  · exact QuadPlanes.series1 2
  · exact QuadPlanes.series9 2
  · exact QuadPlanes.series13 2
  · exact QuadPlanes.series15 2
  · exact QuadPlanes.series1 3

theorem exact_41_21_4 : LowerBound 41 21 4 30 ∧ UpperBound 41 21 4 30 :=
  exactExcept17 21 (by decide) (by decide) (by decide)

theorem exact_49_25_4 : LowerBound 49 25 4 30 ∧ UpperBound 49 25 4 30 :=
  exactExcept17 25 (by decide) (by decide) (by decide)

theorem exact_57_29_4 : LowerBound 57 29 4 30 ∧ UpperBound 57 29 4 30 :=
  exactExcept17 29 (by decide) (by decide) (by decide)

theorem exact_65_33_4 : LowerBound 65 33 4 30 ∧ UpperBound 65 33 4 30 :=
  exactExcept17 33 (by decide) (by decide) (by decide)

theorem exact_73_37_4 : LowerBound 73 37 4 30 ∧ UpperBound 73 37 4 30 :=
  exactExcept17 37 (by decide) (by decide) (by decide)

theorem regular15 (B : Finset (Finset (Fin 29))) (hB : IsCovering 29 15 4 B)
    (hb : B.card ≤ 29) : B.card = 29 ∧ ∀ x, mult B {x} = 15 := by
  refine ⟨le_antisymm hb (lower29 15 (by decide) B hB),?_⟩
  rcases QuadFamily.regularOrLow B hB hb with done|ne
  · exact done
  obtain ⟨⟨q,e,_⟩,_⟩ := restrictLow (k := 15) (by decide) (by decide) (by decide) hB hb ne
  omega

end LeapsInBounds.Proofs.QuadBounds
