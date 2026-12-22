module

public import TripleCover.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Explicit triple coverings

A list of natural numbers records a column for each point. Bit i selects
row i. Duplicate columns stand for different points. The certificate tests
all triples of types, including repetitions, hence it remains valid if we
append extra copies of types already present. Row widths count occurrences.
-/

namespace TripleCover
namespace Masks
open Finset

def common (b x y z : ℕ) : Bool :=
  (x &&& y &&& z &&& (2 ^ b - 1)) != 0

def tested (b : ℕ) (L : List ℕ) : Bool :=
  L.all fun x => L.all fun y => L.all fun z => common b x y z

def widths (m b : ℕ) (L : List ℕ) : Prop :=
  ∀ i : Fin b, L.countP (fun x => x.testBit i.val) ≤ m + 1

def fits (m b : ℕ) (L : List ℕ) : Prop :=
  L.length = 2*m+1 ∧ widths m b L ∧ tested b L = true

theorem bit_witness {b x y z : ℕ} (h : common b x y z = true) :
    ∃ i : Fin b, x.testBit i.val = true ∧ y.testBit i.val = true ∧
                z.testBit i.val = true := by
  by_contra hn
  have hz : x &&& y &&& z &&& (2 ^ b - 1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < b
    · have hh : ¬ (x.testBit i = true ∧ y.testBit i = true ∧ z.testBit i = true) :=
        fun hc => hn ⟨⟨i,hi⟩,hc⟩
      simp [Nat.testBit_and, hi, Bool.and_eq_true] at *
      grind
    · simp [Nat.testBit_and, hi]
  simp [common, hz] at h

theorem from_masks {m b : ℕ} {L : List ℕ} (h : fits m b L) : Achievable m b := by
  obtain ⟨hlen, hw, ht⟩ := h
  simp only [tested, List.all_eq_true] at ht
  let V : List.Vector ℕ (2*m+1) := ⟨L,hlen⟩
  let raw : Rows m b := fun i => univ.filter fun x => (V.get x).testBit i.val = true
  have sm (i : Fin b) : (raw i).card ≤ m+1 := by
    rw [← List.Vector.countP_toList (fun x : ℕ => x.testBit i.val) V]
    exact hw i
  have pad (i : Fin b) : ∃ U : Finset (Pt m), raw i ⊆ U ∧ U ⊆ univ ∧ U.card = m+1 :=
    exists_subsuperset_card_eq (subset_univ _) (sm i) (by simp [Pt]; omega)
  choose B hb using pad
  refine ⟨B, fun i => (hb i).2.2, ?_⟩
  intro x y z _ _ _
  have hv (p : Pt m) : V.get p ∈ L := List.get_mem L ⟨p.val, by rw [hlen];exact p.isLt⟩
  obtain ⟨i,xi,yi,zi⟩ := bit_witness (ht _ (hv x) _ (hv y) _ (hv z))
  exact ⟨i, (hb i).1 (mem_filter.mpr ⟨mem_univ x,xi⟩),
            (hb i).1 (mem_filter.mpr ⟨mem_univ y,yi⟩),
            (hb i).1 (mem_filter.mpr ⟨mem_univ z,zi⟩)⟩

/-- One copy of each point of AG(3,2), with the fourteen planes as rows. -/
def H : List ℕ := [5461,9830,10601,6746,10901,6566,5801,9626]

theorem step {m : ℕ} {L : List ℕ} (h : fits m 14 L) (sub : H ⊆ L) :
    fits (m+4) 14 (L ++ H) ∧ H ⊆ L ++ H := by
  obtain ⟨hlen, hw, ht⟩ := h
  refine ⟨⟨?_,?_,?_⟩, List.subset_append_right _ _⟩
  · rw [List.length_append, hlen, show H.length = 8 from rfl]; omega
  · intro i
    have width4 : ∀ i : Fin 14, H.countP (fun x => x.testBit i.val) = 4 := by
      decide +kernel
    rw [List.countP_append, width4]
    have := hw i
    omega
  · have stay {x : ℕ} (hx : x ∈ L ++ H) : x ∈ L :=
      (List.mem_append.mp hx).elim id (fun hy => sub hy)
    simp only [tested, List.all_eq_true] at ht ⊢
    exact fun x hx y hy z hz => ht x (stay hx) y (stay hy) z (stay hz)


/-- Appending the balanced list preserves the hypotheses for the next step. -/
def Seed (m : ℕ) : Prop := ∃ L, fits m 14 L ∧ H ⊆ L

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

/-- The four starting lists cover all residue classes modulo four. -/
theorem seeds : Seed 9 ∧ Seed 10 ∧ Seed 11 ∧ Seed 12 := by
  refine ⟨⟨H ++ H.take 7 ++ [63,10190,11768,12179], ?_, ?_⟩,
          ⟨H ++ H ++ [63,4053,5801,6566,6746], ?_, ?_⟩,
          ⟨H ++ H ++ H.take 7, ?_, ?_⟩,
          ⟨H ++ H ++ H ++ H.take 1, ?_, ?_⟩⟩ <;>
    first | (unfold fits widths; decide +kernel) | (unfold H; decide +kernel)

theorem seed_all (m : ℕ) (hm : 9 ≤ m) : Seed m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases seeds with ⟨s9,s10,s11,s12⟩
    by_cases e : m = 9
    · exact e ▸ s9
    by_cases f : m = 10
    · exact f ▸ s10
    by_cases g : m = 11
    · exact g ▸ s11
    by_cases i : m = 12
    · exact i ▸ s12
    obtain ⟨L,hL,sub⟩ := ih (m-4) (by omega) (by omega)
    have ok : Seed (m-4+4) := ⟨L ++ H,step hL sub⟩
    rwa [show m-4+4=m by omega] at ok

end Masks

open Masks

/-- Every parameter from k = 10 onwards admits a covering with 14 rows. -/
theorem upper14 {m : ℕ} (hm : 9 ≤ m) : Achievable m 14 := by
  obtain ⟨L,h,_⟩ := seed_all m hm
  exact from_masks h

/-- Witnesses from the La Jolla tables and the restricted 34-point cover. -/
theorem upper13 {m : ℕ} (lo : 6 ≤ m) (hi : m ≤ 8) : Achievable m 13 := by
  have cases : m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases cases with rfl | rfl | rfl
  · apply from_masks (L := [127,911,3223,5291,5573,5842,7753,6884,3938,6961,2552,1852,6430])
    unfold fits widths
    decide +kernel
  · apply from_masks (L := [127,1927,2489,6347,7729,6347,7729,1881,3756,2914,3286,4894,4894,5604,5604])
    unfold fits widths
    decide +kernel
  · apply from_masks (L := [127,1927,6553,6826,7777,3532,5074,5300,5074,3532,127,5913,127,7777,7431,3754,2868])
    unfold fits widths
    decide +kernel

theorem upper {m : ℕ} (hm : 6 ≤ m) : Achievable m (if m ≤ 8 then 13 else 14) := by
  split
  · exact upper13 hm (by omega)
  · exact upper14 (by omega)

end TripleCover
