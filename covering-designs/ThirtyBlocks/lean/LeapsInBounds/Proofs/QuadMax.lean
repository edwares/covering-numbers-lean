module
public import LeapsInBounds.Proofs.QuadPure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! At least half the mass lies on largest supports. No assumption about
    the Fano plane or even the number of attained triples at an anchor. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadMax
open Finset LeapsInBounds.CoveringDesign QuadLower QuadLinks QuadTrace QuadPure

variable {ι α : Type} [DecidableEq α]
variable {S : Finset ι} {R : Finset α} {A : ι → Finset α} {x y z w : ι} {q : ℕ}

structure Model (S : Finset ι) (R : Finset α) (A : ι → Finset α) (q : ℕ) : Prop where
  b : Balanced S R A
  s : ∀ i ∈ S, Sharp S A i
  n : S.card = 8*q

def peaks (S : Finset ι) (A : ι → Finset α) (q : ℕ) :=
  S.filter (fun i => multiplicity S A i = q)

def near (S : Finset ι) (A : ι → Finset α) (y : ι) :=
  S.filter (fun z => (A y ∩ A z).card = 4)

variable (m : Model S R A q)
include m

theorem excess (hy : y ∈ S) :
    (near S A y).card + 4*multiplicity S A y = 4*q := by
  have e (z) (hz : z ∈ S) : (A y ∩ A z).card - 3 =
      (if (A y ∩ A z).card = 4 then 1 else 0) + 4*(if A z = A y then 1 else 0) := by
    by_cases h : A z = A y
    · simp [h,m.b.len y hy]
    have := m.b.pair y z hy hz
    have := (m.s y hy).width z hz h
    split <;> omega
  have t := budget m.b hy
  rw [sum_congr rfl e,sum_add_distrib,← mul_sum,← card_filter,← card_filter,m.n] at t
  unfold near multiplicity
  omega

theorem pure (hx : x ∈ peaks S A q) : Pure S A x := by
  obtain ⟨hx,mx⟩ := mem_filter.mp hx
  intro z hz ne
  have := m.b.pair x z hx hz
  have := (m.s x hx).width z hz ne
  by_contra h
  have t : z ∈ near S A x := mem_filter.mpr ⟨hz,by omega⟩
  have := card_pos.mpr (show (near S A x).Nonempty from ⟨z,t⟩)
  have := excess m hx
  omega

theorem family (hx : x ∈ peaks S A q) (hy : y ∈ S) (d : A y ≠ A x) :
    (group S A x (A x ∩ A y)).card = q := by
  obtain ⟨h,mx⟩ := mem_filter.mp hx
  have n := pure m hx y hy d
  have rev : group S A y (A x ∩ A y) = S.filter (fun i => A i = A x) := by
    ext i
    simp only [group,mem_filter,and_congr_right_iff]
    intro hi
    refine ⟨fun e => ?_,fun e => by rw [e,inter_comm]⟩
    by_contra ne
    have l := pure m hx i hi ne
    have sub : A x ∩ A y ⊆ A x ∩ A i := subset_inter inter_subset_left
      (e.symm.subset.trans inter_subset_right)
    exact noTriangle m.b h hy hi n rfl (eq_of_subset_of_card_le sub (by omega)).symm e
  have a := (m.s x h).half y hy n
  have c := (m.s y hy).half x h (by rw [inter_comm]; exact n)
  rw [inter_comm (A y),rev] at c
  unfold multiplicity at mx
  omega

theorem fullCell (hx : x ∈ peaks S A q) (hy : y ∈ S) (d : A y ≠ A x) :
    (group S A x (A x ∩ A y)).card = q ∧
    ∀ z ∈ group S A x (A x ∩ A y), A z ≠ A y → (A y ∩ A z).card = 4 := by
  have h := (mem_filter.mp hx).1
  have n := pure m hx y hy d
  refine ⟨family m hx hy d,?_⟩
  intro z hz ne
  obtain ⟨hz,e⟩ := mem_filter.mp hz
  have sub := subset_inter
    (inter_subset_right : A x ∩ A y ⊆ A y) (e.symm.subset.trans inter_subset_right)
  have strict := card_lt_card (show A x ∩ A y ⊂ A y ∩ A z from
    ⟨sub, fun r => noTriangle m.b h hy hz n rfl e (Subset.antisymm r sub)⟩)
  have := (m.s y hy).width z hz ne
  omega

theorem manyPeaks : 4*q ≤ (peaks S A q).card := by
  classical
  let P := peaks S A q
  by_cases l : (S \ P).Nonempty
  · obtain ⟨y,hy,top⟩ := exists_max_image _ (multiplicity S A) l
    obtain ⟨hy,np⟩ := mem_sdiff.mp hy
    have lt : multiplicity S A y < q := by
      have a := maxMass m.b hy
      rw [m.n] at a
      have ne : multiplicity S A y ≠ q := fun e => np (mem_filter.mpr ⟨hy,e⟩)
      omega
    let Z := near S A y
    let f := fun x z => if A x ∩ A z = A x ∩ A y then 1 else (0:ℕ)
    have lo (z) (hz : z ∈ Z) : q ≤ ∑ x ∈ P, f x z := by
      obtain ⟨hz,r⟩ := mem_filter.mp hz
      obtain ⟨w,hw,n,t,gt⟩ := opposite m.b m.s hy hz r
      have wp : w ∈ P := by
        by_contra neg
        exact (top w (mem_sdiff.mpr ⟨hw,neg⟩)).not_gt gt
      have e := sides m.b m.s hy hw n rfl hz t (by intro e; rw [e,n] at r; contradiction)
      have eq : A w ∩ A z = A w ∩ A y := e.trans (inter_comm _ _)
      have qw := (mem_filter.mp wp).2
      unfold f
      rw [← card_filter,← qw]
      apply card_le_card
      intro i hi
      obtain ⟨hi,wi⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,by rw [wi,eq]⟩
      unfold multiplicity at qw ⊢
      rw [wi]
      exact qw
    have hi (x) (hx : x ∈ P) : (∑ z ∈ Z, f x z) + multiplicity S A y ≤ q := by
      have d : A y ≠ A x := by
        have mx := (mem_filter.mp hx).2
        unfold multiplicity at lt mx
        intro e
        rw [e,mx] at lt
        omega
      unfold f multiplicity
      rw [← card_filter,← family m hx hy d]
      have dis : Disjoint (Z.filter (fun z => A x ∩ A z = A x ∩ A y))
          (S.filter (fun i => A i = A y)) := by
        apply disjoint_left.mpr
        intro z hz eq
        have r := (mem_filter.mp (mem_filter.mp hz).1).2
        rw [(mem_filter.mp eq).2,inter_self,m.b.len y hy] at r
        contradiction
      rw [← card_union_of_disjoint dis]
      apply card_le_card
      intro z hz
      rcases mem_union.mp hz with hz|hz
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,by rw [(mem_filter.mp hz).2]⟩
    have h₁ := sum_le_sum lo
    have h₂ := sum_le_sum (fun x hx => Nat.le_sub_of_add_le (hi x hx))
    rw [sum_const,smul_eq_mul,sum_comm] at h₁
    rw [sum_const,smul_eq_mul] at h₂
    have ez : Z.card = 4*(q - multiplicity S A y) := by
      have := excess m hy
      unfold Z
      omega
    rw [ez,mul_right_comm] at h₁
    exact Nat.le_of_mul_le_mul_right (h₁.trans h₂) (by omega)
  have h : S ⊆ P := fun i hi => by
    by_contra hp
    exact l ⟨i,mem_sdiff.mpr ⟨hi,hp⟩⟩
  have e := card_le_card h
  rw [m.n] at e
  exact le_trans (by omega : 4*q ≤ 8*q) e

/-- Three distinct supports on one side of an attained triple would
    require at least 16 positions together with an opposite support. -/
theorem atMostTwo (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (n : (A x ∩ A y).card = 3) (ez : A x ∩ A z = A x ∩ A y)
    (ew : A x ∩ A w = A x ∩ A y) (zy : A z ≠ A y) (wy : A w ≠ A y) :
    A w = A z := by
  by_contra wz
  let T := A x ∩ A y
  have sub : T ⊆ A z := ez.symm.subset.trans inter_subset_right
  have sub' : T ⊆ A w := ew.symm.subset.trans inter_subset_right
  have a := card_union_add_card_inter (A y) (A z)
  have c := card_union_add_card_inter (A y ∪ A z) (A w)
  have d := card_union_add_card_inter (A y ∪ A z ∪ A w) (A x)
  have e := card_union_add_card_inter (A w ∩ A y) (A w ∩ A z)
  have u := card_le_card (show A x ∩ A y ⊆ A w ∩ A y ∩ (A w ∩ A z) from
    subset_inter (subset_inter sub' inter_subset_right) (subset_inter sub' sub))
  have v := card_le_card (union_subset (union_subset (union_subset
    (m.b.inside y hy) (m.b.inside z hz)) (m.b.inside w hw)) (m.b.inside x hx))
  rw [inter_comm,inter_union_distrib_left] at c
  rw [inter_comm,inter_union_distrib_left,inter_union_distrib_left,ez,ew,union_self,union_self] at d
  rw [m.b.rows] at v
  have := (m.s y hy).width z hz zy
  have := (m.s w hw).width y hy (Ne.symm wy)
  have := (m.s w hw).width z hz (Ne.symm wz)
  have := m.b.len x hx
  have := m.b.len y hy
  have := m.b.len z hz
  have := m.b.len w hw
  omega

theorem noCommon (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (n : (A y ∩ A z).card = 4) (e : A y ∩ A w = A y ∩ A z)
    (f : A z ∩ A w = A y ∩ A z) : False := by
  obtain ⟨x,hx,t,sub⟩ := (m.s y hy).line z hz n
  have a := sides m.b m.s hy hx t rfl hz sub (by intro h; rw [h,t] at n; contradiction)
  have b := sides m.b m.s hy hx t rfl hw
    ((subset_inter inter_subset_left sub).trans (e.symm.subset.trans inter_subset_right))
    (by rw [e]; intro h; rw [h,t] at n; contradiction)
  have r := inter_comm (A y) (A x)
  have zy : A z ≠ A y := by intro h; rw [h,inter_self,m.b.len y hy] at n; contradiction
  have wy : A w ≠ A y := by intro h; rw [h,inter_self] at e; rw [← e,m.b.len y hy] at n; contradiction
  have s := atMostTwo m hx hy hz hw (r ▸ t) (a.trans r) (b.trans r) zy wy
  rw [s,inter_self] at f
  rw [← f,m.b.len z hz] at n
  contradiction

/-- Distinct singleton classes use disjoint groups of size q, all
    on the nonmaximum side of the mass bound. -/
theorem singles (hq : 3 ≤ q) {L : Finset ι} (sub : L ⊆ S)
    (one : ∀ y ∈ L, ∀ z ∈ S, A z = A y → z = y) : L.card ≤ 4 := by
  classical
  let P := peaks S A q
  let D := S \ P
  have size := manyPeaks m
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by unfold P; omega)
  have small (y) (hy : y ∈ L) : y ∉ P := by
    intro h
    have eq : S.filter (fun z => A z = A y) ⊆ {y} := by
      intro z hz
      exact mem_singleton.mpr (one y hy z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
    have t := card_le_card eq
    rw [card_singleton] at t
    have a := (mem_filter.mp h).2
    unfold multiplicity at a
    omega
  have diff (y) (hy : y ∈ L) : A y ≠ A x := by
    intro e
    exact small y hy ((one y hy x (mem_filter.mp hx).1 e.symm) ▸ hx)
  let g := fun z => A x ∩ A z
  have inc (y) (hy : y ∈ L) : group S A x (g y) ⊆ D := by
    intro z hz
    have hz' := (mem_filter.mp hz).1
    refine mem_sdiff.mpr ⟨hz',fun h => ?_⟩
    by_cases ne : A z = A y
    · exact small y hy ((one y hy z hz' ne) ▸ h)
    have a := (fullCell m hx (sub hy) (diff y hy)).2 z hz ne
    rw [inter_comm,pure m h y (sub hy) (Ne.symm ne)] at a
    contradiction
  have inj : Set.InjOn g L := by
    intro y hy z hz e
    by_contra no
    have ne : A z ≠ A y := fun a => no (one y hy z (sub hz) a).symm
    have t : group S A x (g y) ⊆ {y,z} := by
      intro w hw
      obtain ⟨hw,ew⟩ := mem_filter.mp hw
      simp only [mem_insert,mem_singleton]
      by_cases eq : A w = A y
      · exact Or.inl (one y hy w hw eq)
      exact Or.inr (one z hz w hw (atMostTwo m (mem_filter.mp hx).1 (sub hy) (sub hz)
        hw (pure m hx y (sub hy) (diff y hy)) e.symm ew ne eq))
    have a := (card_le_card t).trans card_le_two
    rw [show (group S A x (g y)).card = q from family m hx (sub hy) (diff y hy)] at a
    omega
  have lo (y) (hy : y ∈ L) : q ≤ ∑ z ∈ D, if g z = g y then 1 else (0:ℕ) := by
    rw [← card_filter,← family m hx (sub hy) (diff y hy)]
    exact card_le_card fun z hz => mem_filter.mpr ⟨inc y hy hz,(mem_filter.mp hz).2⟩
  have hi (z) (_ : z ∈ D) : (∑ y ∈ L, if g z = g y then 1 else (0:ℕ)) ≤ 1 := by
    rw [← card_filter]
    apply card_le_one.mpr
    intro y hy w hw
    exact inj (mem_filter.mp hy).1 (mem_filter.mp hw).1
      ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hw).2)
  have a := sum_le_sum lo
  have b := sum_le_sum hi
  rw [sum_const,smul_eq_mul,sum_comm] at a
  rw [sum_const,smul_eq_mul,Nat.mul_one] at b
  have c : D.card ≤ 4*q := by
    unfold D P peaks
    rw [card_sdiff_of_subset (filter_subset _ _),m.n]
    unfold peaks at size
    omega
  exact Nat.le_of_mul_le_mul_right ((a.trans b).trans c) (by omega)

end LeapsInBounds.Proofs.QuadMax
