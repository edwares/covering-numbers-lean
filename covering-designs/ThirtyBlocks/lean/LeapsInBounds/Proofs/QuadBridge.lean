module
public import LeapsInBounds.Proofs.QuadLower
public import LeapsInBounds.Proofs.QuadPlanes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs

/-! Four exact tails and two conditional capacity lemmas for k = 17.
    The link classification and the production of these hypotheses are outstanding. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadBridge
open Finset LeapsInBounds.CoveringDesign QuadLower QuadPlanes

theorem exactTail (k : ℕ) (hk : 43 ≤ k)
    (hr : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 5 ∨ k % 8 = 7) :
    LowerBound (2*k-1) k 4 30 ∧ UpperBound (2*k-1) k 4 30 := by
  refine ⟨bound30 k hk, ?_⟩
  rcases hr with h|h|h|h
  · have r := series15 ((k-16)/8)
    rw [← show 2*k-1 = 31+16*((k-16)/8) by omega, ← show k = 16+8*((k-16)/8) by omega] at r
    exact r
  · have r := series1 ((k-9)/8)
    rw [← show 2*k-1 = 17+16*((k-9)/8) by omega, ← show k = 9+8*((k-9)/8) by omega] at r
    exact r
  · have r := series9 ((k-13)/8)
    rw [← show 2*k-1 = 25+16*((k-13)/8) by omega, ← show k = 13+8*((k-13)/8) by omega] at r
    exact r
  · have r := series13 ((k-15)/8)
    rw [← show 2*k-1 = 29+16*((k-15)/8) by omega, ← show k = 15+8*((k-15)/8) by omega] at r
    exact r

def load {n : ℕ} (D : Fin n → Finset (Fin 8)) (r : Fin 8) :=
  (univ.filter (fun i => r ∈ D i)).card

theorem capacity {n q : ℕ} (R : Finset (Fin 8)) (D : Fin n → Finset (Fin 8))
    (h : ∀ r ∈ R, load D r ≤ q) :
    ∑ i, (R ∩ D i).card ≤ R.card * q := by
  have a := sum_le_sum h
  unfold load at a
  simp only [card_filter] at a
  rw [sum_comm, sum_const, smul_eq_mul] at a
  have e (i : Fin n) : R ∩ D i = R.filter (· ∈ D i) := by ext; simp
  simp only [e, card_filter]
  exact a

/-- P has the four members of P_i. Q has the other members of U_0 and all of V_i.
    R is the D-trace of any one P_i point. U is the D-trace of one matched V_i point. -/
theorem caseI (R U : Finset (Fin 8)) (D : Fin 31 → Finset (Fin 8))
    (P Q : Finset (Fin 31)) (hp : P.card = 4) (hq : Q.card = 3)
    (dis : ∀ i ∈ P, i ∉ Q) (hr : R.card = 4) (hu : U.card ≤ 5)
    (sub : R ⊆ U) (ps : ∀ i ∈ P, D i ⊆ U ∧ (D i).card = 4)
    (qs : ∀ i ∈ Q, R ⊆ D i)
    (pair : ∀ i, 2 ≤ (R ∩ D i).card)
    (cap : ∀ r ∈ R, load D r ≤ 17) : False := by
  have step (i : Fin 31) (_ : i ∈ univ) :
      2 + (if i ∈ P then 1 else 0) + (if i ∈ Q then 2 else 0) ≤ (R ∩ D i).card := by
    by_cases h : i ∈ P
    · rw [ite_eq_left h, ite_eq_right (dis i h)]
      obtain ⟨a,b⟩ := ps i h
      have t := card_le_card (union_subset sub a)
      have t' := card_union_add_card_inter R (D i)
      omega
    · rw [ite_eq_right h]
      split
      · rename_i e
        rw [inter_eq_left.mpr (qs i e),hr]
      · exact pair i
  have x := (sum_le_sum step).trans (capacity R D cap)
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul,
    card_univ, Fintype.card_fin, hr] at x
  simp [hp,hq] at x

/-- C consists of the four chosen points. E consists of the four on I and the
    sixteen outside the pencil. z is an unchosen K point meeting R. -/
theorem caseII (R : Finset (Fin 8)) (D : Fin 28 → Finset (Fin 8))
    (C E : Finset (Fin 28)) (hc : C.card = 4) (he : E.card = 20)
    (dis : ∀ i ∈ C, i ∉ E) (hr : R.card = 4)
    (cs : ∀ i ∈ C, R ⊆ D i) (es : ∀ i ∈ E, 2 ≤ (R ∩ D i).card)
    (z : Fin 28) (zc : z ∉ C) (ze : z ∉ E) (hz : 1 ≤ (R ∩ D z).card)
    (cap : ∀ r ∈ R, load D r ≤ 14) : False := by
  have step (i : Fin 28) (_ : i ∈ univ) :
      (if i ∈ C then 4 else 0) + (if i ∈ E then 2 else 0) ≤ (R ∩ D i).card := by
    by_cases h : i ∈ C
    · rw [ite_eq_left h, ite_eq_right (dis i h), inter_eq_left.mpr (cs i h), hr]
    · rw [ite_eq_right h]
      split
      · rename_i e
        exact es i e
      · simp
  have x := lt_of_lt_of_le (sum_lt_sum step ⟨z, mem_univ z, by simpa [zc,ze] using hz⟩)
    (capacity R D cap)
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, hr] at x
  simp [hc,he] at x
end LeapsInBounds.Proofs.QuadBridge
