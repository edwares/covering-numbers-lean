module
public import LeapsInBounds.Proofs.QuadLinks
public import LeapsInBounds.Proofs.QuadMarked
public import LeapsInBounds.Proofs.QuadFrame
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Extract the traces from an actual covering. The marked configurations
    required below only mention incidences through x or y. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadCut
open Finset LeapsInBounds.CoveringDesign QuadLower QuadLinks QuadMarked QuadBridge

variable {v k n : ℕ} {B : Finset (Finset (Fin v))} {x y : Fin v}

noncomputable def enumerate {α : Type} {S : Finset α} (hn : S.card = n) (i : Fin n) :=
  ((equivFinOfCardEq hn).symm i).val

theorem inSet {α : Type} {S : Finset α} (hn : S.card = n) (i : Fin n) :
    enumerate hn i ∈ S := ((equivFinOfCardEq hn).symm i).property

theorem inj {α : Type} {S : Finset α} (hn : S.card = n) :
    Function.Injective (enumerate hn) :=
  fun _ _ h => (equivFinOfCardEq hn).symm.injective (Subtype.ext h)

noncomputable def pull {α : Type} [DecidableEq α] {R : Finset α} (hr : R.card = 8)
    (S : Finset α) := univ.filter (fun i => enumerate hr i ∈ S)

theorem pullInter {α : Type} [DecidableEq α] {R : Finset α} (hr : R.card = 8)
    (S T : Finset α) : pull hr S ∩ pull hr T = pull hr (S ∩ T) := by
  ext; simp [pull]

theorem pullSize {α : Type} [DecidableEq α] {R : Finset α} (hr : R.card = 8)
    (S : Finset α) : (pull hr S).card = (R ∩ S).card := by
  apply card_bij (fun i _ => enumerate hr i)
  · intro i h
    exact mem_inter.mpr ⟨inSet hr i,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => inj hr h
  intro a ha
  obtain ⟨h,h'⟩ := mem_inter.mp ha
  let i := equivFinOfCardEq hr ⟨a,h⟩
  have e : enumerate hr i = a := by simp [enumerate,i]
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,e.symm ▸ h'⟩,e⟩

def first (B : Finset (Finset (Fin v))) (x y : Fin v) (p : Fin n → Fin v) (i : Fin n) :=
  front B x y ∩ col B (p i)

noncomputable def rest (hr : (back B x y).card = 8) (p : Fin n → Fin v) (i : Fin n) :=
  pull hr (col B (p i))

theorem size (hr : (back B x y).card = 8) (p : Fin n → Fin v) (i : Fin n) :
    (first B x y p i).card + (rest hr p i).card = mult B {p i} := by
  unfold rest
  rw [pullSize,← colCard]
  exact partition (contained _ _)

theorem splitCover (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hr : (back B x y).card = 8) (p : Fin n → Fin v) :
    Split (first B x y p) (rest hr p) := by
  have join (L S T : Finset (Finset (Fin v))) : L ∩ S ∩ (L ∩ T) = L ∩ (S ∩ T) := by
    ext; simp only [mem_inter]; grind
  have count (S : Finset (Finset (Fin v))) (hs : S ⊆ B) :
      (front B x y ∩ S).card + (back B x y ∩ S).card = S.card := partition hs
  constructor
  · intro i j
    simp only [first,rest,join,pullInter,pullSize]
    rw [count _ (inter_subset_left.trans (contained _ _))]
    exact meet2 hv hk hB _ _
  · intro i j l
    simp only [first,rest,join,pullInter,pullSize]
    rw [count _ (inter_subset_right.trans (contained _ _))]
    exact meet3 hv hk hB _ _ _
  · intro i j l u
    simp only [first,rest,join,pullInter,pullSize]
    rw [count _ (inter_subset_right.trans (contained _ _))]
    exact meet4 (by omega) hB _ _ _ _

theorem room (hB : IsCovering v k 4 B) (hr : (back B x y).card = 8)
    {p : Fin n → Fin v} (hp : Function.Injective p) (Z : Finset (Fin v))
    (avoid : ∀ i, p i ∉ Z) (full : ∀ a ∈ back B x y, Z ⊆ a) (r : Fin 8) :
    load (rest hr p) r ≤ k - Z.card := by
  let a := enumerate hr r
  have ma : a ∈ back B x y := inSet hr r
  have c : (a \ Z).card = k-Z.card := by
    rw [card_sdiff_of_subset (full a ma),hB.1 a (mem_sdiff.mp ma).1]
  rw [← c]
  apply card_le_card_of_injOn p _ hp.injOn
  intro i hi
  have mi := (mem_filter.mp hi).2
  have mi' := (mem_filter.mp mi).2
  exact mem_sdiff.mpr ⟨(mem_filter.mp mi').2,avoid i⟩

theorem fewBad (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card = 29) (hs : (low B).card ≤ k - 12) (h : 12 ≤ k)
    (hr : (back B x y).card = 8) {p : Fin n → Fin v} (hp : Function.Injective p) :
    (univ.filter (fun i => 15 < (first B x y p i).card + (rest hr p i).card)).card ≤ 3 := by
  let H := univ.filter (fun z => 15 < mult B {z})
  have c := QuadFrame.census hv hk hB
  rw [hb] at c
  have q (z : Fin v) (_ : z ∈ univ) :
      (if mult B {z} = 14 then 1 else 0) + (if mult B {z} = 15 then 1 else 0) +
        (if 15 < mult B {z} then 1 else 0) ≤ 1 := by split <;> split <;> split <;> omega
  have a := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,← card_filter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at a
  change (low B).card + (QuadFrame.middle B).card + H.card ≤ v*1 at a
  have nH : H.card ≤ 3 := by omega
  refine le_trans (card_le_card_of_injOn p ?_ hp.injOn) nH
  intro i hi
  have e := (mem_filter.mp hi).2
  rw [size] at e
  exact mem_filter.mpr ⟨mem_univ _,e⟩

section Mark
variable {A : Finset (Finset (Fin 33))} {u w : Fin 33}

theorem smallCover (hA : IsCovering 33 17 4 A) (hb : A.card = 29)
    (hu : u ∈ low A) (hw : w ∈ low A) (h : w ≠ u) (hs : (low A).card ≤ 5)
    {p : Fin 31 → Fin 33} (hp : Function.Injective p) (m : Small (first A u w p)) : False := by
  have hv : 33+1 = 2*17 := by decide
  have hr : (back A u w).card = 8 := by rw [backLen hv (by decide) hA hu hw h,hb]
  exact smallImpossible m (splitCover hv (by decide) hA hr p)
    (fewBad hv (by decide) hA hb hs (by decide) hr hp)
    (room hA hr hp ∅ (by simp) (fun _ _ => empty_subset _))

/-- Three partners, with the remaining points on common triples.
    No bound on the total number of low points is needed here. -/
structure FullMark (A : Finset (Finset (Fin 33))) (u w : Fin 33) where
  Z : Finset (Fin 33)
  nz : Z.card = 3
  zx (z) : z ∈ Z → z ≠ u
  zy (z) : z ∈ Z → z ≠ w
  same (z) : z ∈ Z → link A u z = link A u w
  p : Fin 28 → Fin 33
  hp : Function.Injective p
  avoid (i) : p i ∉ Z
  pencil : Pencil (first A u w p)

theorem fullCover (hA : IsCovering 33 17 4 A) (hb : A.card = 29)
    (hu : u ∈ low A) (hw : w ∈ low A) (h : w ≠ u) (m : FullMark A u w) : False := by
  have hv : 33+1 = 2*17 := by decide
  have hr : (back A u w).card = 8 := by rw [backLen hv (by decide) hA hu hw h,hb]
  have seven' := seven hv (by decide) hA hu h
  have frontZ (z) (hz : z ∈ m.Z) : front A u w ∩ col A z = link A u w :=
    partner hv (by decide) hA hu hw h (m.zx z hz) (m.zy z hz) (m.same z hz)
  have notLow (z) (hz : z ∈ m.Z) : z ∉ low A := by
    intro hl
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (m.Z.erase z).card by
      rw [card_erase_of_mem hz,m.nz]; decide)
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    have r := (repeated hv (by decide) hA hb.le hu hw hl h (m.zx a ha)
      (m.zy a ha) (m.zx z hz) (m.zy z hz) (Ne.symm ne) (m.same a ha)).2.2
    rw [inter_eq_left.mpr ((frontZ z hz).symm.subset.trans inter_subset_right),seven'] at r
    contradiction
  have full (a) (ha : a ∈ back A u w) : m.Z ⊆ a := by
    intro z hz
    have lo : 15 ≤ mult A {z} := by
      have := deg hv (by decide) hA z
      have ne : mult A {z} ≠ 14 := fun e => notLow z hz (mem_filter.mpr ⟨mem_univ _,e⟩)
      omega
    have e : (front A u w ∩ col A z).card + (back A u w ∩ col A z).card = (col A z).card :=
      partition (contained _ _)
    rw [frontZ z hz,seven',colCard] at e
    have inc : back A u w ⊆ col A z := inter_eq_left.mp
      (eq_of_subset_of_card_le inter_subset_left (by omega))
    exact (mem_filter.mp (inc ha)).2
  have cap : ∀ r, load (rest hr m.p) r ≤ 14 := by
    have c := room hA hr m.hp m.Z m.avoid full
    rw [m.nz] at c
    exact c
  have minD (i) (_ : i ∈ univ) : 4 ≤ (rest hr m.p i).card := by
    have e := size hr m.p i
    rw [m.pencil.len] at e
    have d := deg hv (by decide) hA (m.p i)
    by_contra h'
    have hl : m.p i ∈ low A := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have small := m.pencil.len i
    unfold first at small
    have xu : m.p i ≠ u := by
      intro eq
      rw [eq,inter_eq_right.mpr (show col A u ⊆ front A u w from subset_union_left),len hu] at small
      contradiction
    have xw : m.p i ≠ w := by
      intro eq
      rw [eq,inter_eq_right.mpr (show col A w ⊆ front A u w from subset_union_right),len hw] at small
      contradiction
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < m.Z.card by rw [m.nz]; decide)
    exact notLow z hz (repeated hv (by decide) hA hb.le hu hw hl h (m.zx z hz)
      (m.zy z hz) xu xw (fun eq => m.avoid i (eq.symm ▸ hz)) (m.same z hz)).2.1
  have eq := (sum_eq_sum_iff_of_le minD).mp (by
    have lim := capacity univ (rest hr m.p) (fun r _ => cap r)
    simp at lim
    have l := sum_le_sum minD
    simp at l
    simp
    omega)
  refine pencilImpossible m.pencil (splitCover hv (by decide) hA hr m.p) ?_ cap
  intro i
  rw [m.pencil.len,← eq i (mem_univ _)]

end Mark
end LeapsInBounds.Proofs.QuadCut
