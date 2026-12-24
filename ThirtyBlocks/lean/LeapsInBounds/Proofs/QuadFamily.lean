module
public import LeapsInBounds.Proofs.QuadCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Conditional reduction. Classes and the two marked shapes are inputs, not axioms.
    The class argument needs only sizes and intersections within a type. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadFamily
open Finset LeapsInBounds.CoveringDesign QuadLower QuadLinks QuadCut QuadMarked

variable {v k : ℕ} {B : Finset (Finset (Fin v))} {x y z : Fin v}

def cell (B : Finset (Finset (Fin v))) (x y : Fin v) :=
  (univ.erase x).filter (fun z => link B x z = link B x y)

theorem memCell : z ∈ cell B x y ↔ z ≠ x ∧ link B x z = link B x y := by
  simp [cell]

/-- Project the geometry of (2) to its three class widths and four slots per type. -/
structure Classes (B : Finset (Finset (Fin v))) (x : Fin v) (k : ℕ) where
  q : ℕ
  a : ℕ
  split : a ≤ q
  factor : k = 4*q + 1
  tag : Fin v → Fin 3
  slot : Fin v → Fin 4
  width (y : Fin v) : y ≠ x → (cell B x y).card =
    if tag y = 0 then q else if tag y = 1 then a else q-a
  identify (y z : Fin v) : y ≠ x → z ≠ x → tag y = tag z → slot y = slot z → z ∈ cell B x y
  separate (y z : Fin v) : y ≠ x → z ≠ x → tag y = tag z → z ∉ cell B x y →
    (link B x y ∩ col B z).card = 3

/-- A repeated class containing a low point is a double and all other low
    points meet it four times. This statement never uses divisibility. -/
theorem double (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card ≤ 29) (hs : 4 ≤ (low B).card) (hx : x ∈ low B)
    (hy : y ∈ low B) (yx : y ≠ x) (hz : z ∈ cell B x y) (zy : z ≠ y) :
    B.card = 29 ∧ cell B x y = {y,z} ∧
    ∀ w ∈ low B, w ≠ x → w ∉ cell B x y → (link B x y ∩ col B w).card = 4 := by
  have each (u) (hu : u ∈ cell B x y) (uy : u ≠ y) : B.card = 29 ∧ u ∈ low B := by
    have h : ¬ low B ⊆ {x,y,u} := fun a =>
      (show ¬ (low B).card ≤ 3 by omega) ((card_le_card a).trans card_le_three)
    obtain ⟨w,hw,hn⟩ := not_subset.mp h
    simp only [mem_insert,mem_singleton,not_or] at hn
    obtain ⟨ux,eq⟩ := memCell.mp hu
    have t := repeated hv hk hB hb hx hy hw yx ux uy hn.1 hn.2.1 hn.2.2 eq
    exact ⟨t.1,t.2.1⟩
  obtain ⟨zx,same⟩ := memCell.mp hz
  have hits (w) (hw : w ∈ low B) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) :=
    (repeated hv hk hB hb hx hy hw yx zx zy wx wy wz same).2.2
  refine ⟨(each z hz zy).1,?_,?_⟩
  · ext w
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hw
      by_contra hn
      obtain ⟨wy,wz⟩ := not_or.mp hn
      obtain ⟨wx,eq⟩ := memCell.mp hw
      have t := hits w (each w hw wy).2 wx wy wz
      have sub : link B x y ⊆ col B w := eq.symm.subset.trans inter_subset_right
      rw [inter_eq_left.mpr sub,seven hv hk hB hx yx] at t
      contradiction
    rintro (rfl|rfl)
    · exact memCell.mpr ⟨yx,rfl⟩
    · exact hz
  intro w hw wx hn
  exact hits w hw wx (fun e => hn (e.symm ▸ memCell.mpr ⟨yx,rfl⟩)) (fun e => hn (e.symm ▸ hz))

theorem lowLimit (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card ≤ 29) (hx : x ∈ low B) (c : Classes B x k)
    (range : B.card ≤ 28 ∨ 16 ≤ k) : (low B).card ≤ 5 := by
  by_contra high
  let L := (low B).erase x
  have cardL : 5 ≤ L.card := by unfold L; rw [card_erase_of_mem hx]; omega
  have good (y) (hy : y ∈ L) : y ≠ x ∧ y ∈ low B := mem_erase.mp hy
  have cf := c.factor
  have ca := c.split
  have manyL : 3 ≤ c.q := by omega
  have dup (y) (hy : y ∈ L) (d : 2 ≤ (cell B x y).card) :
      B.card = 29 ∧ (cell B x y).card = 2 ∧
      ∀ w ∈ L, c.tag w = c.tag y → w ∈ cell B x y := by
    have n : ¬ cell B x y ⊆ {y} := by
      intro h
      have := card_le_card h
      rw [card_singleton] at this
      omega
    obtain ⟨u,hu,ne⟩ := not_subset.mp n
    rw [mem_singleton] at ne
    obtain ⟨yx,yl⟩ := good y hy
    obtain ⟨b,e,h⟩ := double hv hk hB hb (by omega) hx yl yx hu ne
    refine ⟨b,by rw [e,card_pair_eq_two_iff.mpr (Ne.symm ne)],?_⟩
    intro w hw ht
    by_contra out
    have := h w (good w hw).2 (good w hw).1 out
    have := c.separate y w yx (good w hw).1 ht.symm out
    omega
  have le (y) (hy : y ∈ L) : (cell B x y).card ≤ 2 := by
    by_contra h
    have := (dup y hy (by omega)).2.1
    omega
  by_cases one : ∃ y ∈ L, (cell B x y).card = 1
  · obtain ⟨y,hy,ny⟩ := one
    have same (z) (hz : z ∈ L) : c.tag z = c.tag y ∧ (cell B x z).card = 1 := by
      have d : (cell B x z).card = 2 → B.card = 29 := fun a => (dup z hz a.ge).1
      have m := le z hz
      have cy := c.width y (good y hy).1
      have cz := c.width z (good z hz).1
      split at cy <;> try split at cy
      all_goals split at cz <;> try split at cz
      all_goals omega
    have inj : Set.InjOn c.slot ↑L := by
      intro a ha b hbb e
      have f := c.identify a b (good a ha).1 (good b hbb).1
        ((same a ha).1.trans (same b hbb).1.symm) e
      have g : cell B x a = {a} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (memCell.mpr ⟨(good a ha).1,rfl⟩))
        (by rw [card_singleton,(same a ha).2])).symm
      rw [g,mem_singleton] at f
      exact f.symm
    have h := card_le_univ (L.image c.slot)
    rw [card_image_of_injOn inj,Fintype.card_fin] at h
    omega
  have two (y) (hy : y ∈ L) : 2 ≤ (cell B x y).card := by
    have p := card_pos.mpr (show (cell B x y).Nonempty from
      ⟨y,memCell.mpr ⟨(good y hy).1,rfl⟩⟩)
    have n : (cell B x y).card ≠ 1 := fun e => one ⟨y,hy,e⟩
    omega
  have tags (y) (hy : y ∈ L) : c.tag y ∈ ({1,2} : Finset (Fin 3)) := by
    have t := le y hy
    have w := c.width y (good y hy).1
    simp only [mem_insert,mem_singleton]
    split at w <;> omega
  have fibre (i : Fin 3) (_ : i ∈ ({1,2} : Finset (Fin 3))) :
      ∑ y ∈ L with c.tag y = i, (1:ℕ) ≤ 2 := by
    let S := L.filter (fun y => c.tag y = i)
    rw [sum_const,smul_eq_mul,Nat.mul_one]
    change S.card ≤ 2
    by_cases h : S.Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hy,ty⟩ := mem_filter.mp hy
      apply le_trans _ (le y hy)
      apply card_le_card
      intro z hz
      obtain ⟨hz,tz⟩ := mem_filter.mp hz
      exact (dup y hy (two y hy)).2.2 z hz (tz.trans ty.symm)
    simp [not_nonempty_iff_eq_empty.mp h]
  have h := sum_le_sum fibre
  rw [sum_fiberwise_of_maps_to tags,sum_const,smul_eq_mul,sum_const,smul_eq_mul,
    card_pair_eq_two_iff.mpr (by decide : (1:Fin 3) ≠ 2)] at h
  omega

/-- Only a local existence statement about each low link. -/
def Classified (B : Finset (Finset (Fin v))) (k : ℕ) : Prop :=
  ∀ x ∈ low B, Nonempty (Classes B x k)

/-- The two possible simultaneous markings of the same 21 rows at 17. -/
def Marked (A : Finset (Finset (Fin 33))) : Prop :=
  ∀ u ∈ low A, ∀ w ∈ low A, w ≠ u →
    (∃ p : Fin 31 → Fin 33, Function.Injective p ∧ Nonempty (Small (first A u w p))) ∨
    Nonempty (FullMark A u w)

theorem noShort (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card ≤ 28) (cls : Classified B k) : False := by
  have s := many hv hk hB
  have a := Nat.mul_le_mul_right k hb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (low B).card by omega)
  obtain ⟨c⟩ := cls x hx
  have f := c.factor
  have := lowLimit hv hk hB (by omega) hx c (Or.inl hb)
  omega

theorem only17 (hv : v+1 = 2*k) (hk : 16 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card ≤ 29) (cls : Classified B k) :
    k = 17 ∧ B.card = 29 ∧ 2 ≤ (low B).card ∧ (low B).card ≤ 5 := by
  have s := many hv (by omega) hB
  have a := Nat.mul_le_mul_right k hb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (low B).card by omega)
  obtain ⟨c⟩ := cls x hx
  have f := c.factor
  have := lowLimit hv (by omega) hB hb hx c (Or.inr hk)
  have b : ¬ B.card ≤ 28 := fun short => noShort hv (by omega) hB short cls
  omega

theorem finish17 {A : Finset (Finset (Fin 33))} (hA : IsCovering 33 17 4 A)
    (hb : A.card ≤ 29) (cls : Classified A 17) (mark : Marked A) : False := by
  obtain ⟨_,b,lo,hi⟩ := only17 (by decide) (by decide) hA hb cls
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (low A).card by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((low A).erase u).card by
    rw [card_erase_of_mem hu]; omega)
  obtain ⟨ne,hw⟩ := mem_erase.mp hw
  rcases mark u hu w hw ne with ⟨p,hp,⟨m⟩⟩|⟨m⟩
  · exact smallCover hA b hu hw ne hi hp m
  exact fullCover hA b hu hw ne (Classical.choice m)

theorem lowerIf (k : ℕ) (hk : 16 ≤ k)
    (cls : ∀ j : ℕ, 16 ≤ j → j ≤ 34 →
      ∀ B : Finset (Finset (Fin (2*j-1))), IsCovering (2*j-1) j 4 B →
        B.card ≤ 29 → Classified B j)
    (mark : ∀ A : Finset (Finset (Fin 33)), IsCovering 33 17 4 A →
      A.card = 29 → Classified A 17 → Marked A) : LowerBound (2*k-1) k 4 30 := by
  by_cases tail : 35 ≤ k
  · exact QuadFrame.lower35 k tail
  intro B hB
  by_contra h
  have hb : B.card ≤ 29 := by omega
  have c := cls k hk (by omega) B hB hb
  obtain ⟨rfl,b,_⟩ := only17 (by omega) hk hB hb c
  exact finish17 hB hb c (mark B hB b c)

/-- For a possible 29-block example at 15 the only other route is a low link. -/
theorem regularOrLow (A : Finset (Finset (Fin 29))) (hA : IsCovering 29 15 4 A)
    (hb : A.card ≤ 29) : (∀ x, mult A {x} = 15) ∨ (low A).Nonempty := by
  by_cases h : (low A).Nonempty
  · exact Or.inr h
  have a := extendCount hA ∅
  simp only [sdiff_empty, insert_empty_eq, card_empty, Nat.sub_zero] at a
  rw [show mult A ∅ = A.card by simp [mult]] at a
  have e (x : Fin 29) (_ : x ∈ univ) : 15 ≤ mult A {x} := by
    have := deg (by decide) (by decide) hA x
    have n : mult A {x} ≠ 14 := fun p => h ⟨x,mem_filter.mpr ⟨mem_univ _,p⟩⟩
    omega
  have l := sum_le_sum e
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at l
  have eq := (sum_eq_sum_iff_of_le e).mp (by
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]; omega)
  exact Or.inl (fun x => (eq x (mem_univ _)).symm)

end LeapsInBounds.Proofs.QuadFamily
