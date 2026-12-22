module

public import TripleCover.Graph
public import TripleCover.OneSat

@[expose] public section

/-! Incidence equations for the surviving one-common-row clique. -/
namespace TripleCover.One
open Finset

variable {α : Type} {X : Finset α} {p : α → ℕ} {m g : ℕ}

def six : Finset ℕ := {206, 316, 481, 626, 665, 775}
def eight : Finset ℕ := {206, 316, 481, 626, 665, 775, 938, 980}
def freq (S : Finset α) (f : α → ℕ) (i : ℕ) : ℕ :=
  (S.filter fun u => f u = i).card

theorem row_equation (hp : ∀ u ∈ X, p u ∈ eight)
    (mass : ∀ i : ℕ, i < 10 → (X.filter fun u => (p u).testBit i).card +
      (if i < 1 then 3 else if i < 7 then 2 else 1) = m + 1) (i : ℕ) (hi : i < 10) :
    (∑ j ∈ eight, if j.testBit i then freq X p j else 0) +
      (if i < 1 then 3 else if i < 7 then 2 else 1) = m + 1 := by
  have hs := sum_fiberwise_of_maps_to' hp (fun j => if j.testBit i then (1 : ℕ) else 0)
  have hh : ∀ j ∈ eight, (∑ _u ∈ X with p _u = j, if j.testBit i then (1 : ℕ) else 0) =
      if j.testBit i then freq X p j else 0 := by
    intro j _
    by_cases h : j.testBit i <;> simp [h, freq]
  rw [sum_congr rfl hh, ← card_filter] at hs
  rw [hs, mass i hi]

set_option maxHeartbeats 3000000 in
theorem regular (hm : 6 ≤ m)
    (hp : ∀ u ∈ X, p u ∈ ([206,316,481,626,665,775,938,980] : List ℕ))
    (mass : ∀ i : ℕ, i < 10 → (X.filter fun u => (p u).testBit i).card +
      (if i < 1 then 3 else if i < 7 then 2 else 1) = m + 1) :
    ∃ g : ℕ, 2 ≤ g ∧ m = 3*g+2 ∧ ∀ i ∈ six, freq X p i = g := by
  have hp' : ∀ u ∈ X, p u ∈ eight := by
    intro u hu
    simpa [eight] using hp u hu
  have h := row_equation hp' mass
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  simp +decide [eight, sum_insert] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨freq X p 206, by omega, by omega, ?_⟩
  intro i hi
  simp only [six, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem total6_count (hp : ∀ u ∈ X, p u ∈ six) : X.card = total6 (freq X p) := by
  have h := card_eq_sum_card_fiberwise (f := p) (t := six) (s := X) hp
  change X.card = ∑ i ∈ six, freq X p i at h
  simpa [six, sum_insert, total6, add_assoc] using h

end TripleCover.One
