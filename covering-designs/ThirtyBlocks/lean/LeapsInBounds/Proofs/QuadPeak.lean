module
public import LeapsInBounds.Proofs.QuadMax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Geometry at maximum supports in a link on 32 indices. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadPeak
open Finset QuadTrace QuadPure QuadMax

variable {ι α : Type} [DecidableEq α] {S : Finset ι} {R : Finset α}
  {A : ι → Finset α} {x y z w : ι} {r : α}

abbrev P (S : Finset ι) (A : ι → Finset α) := peaks S A 4
abbrev G (S : Finset ι) (A : ι → Finset α) (x y : ι) := group S A x (A x ∩ A y)
def copies (S : Finset ι) (A : ι → Finset α) (x : ι) := S.filter (fun i => A i = A x)
theorem mem (h : x ∈ P S A) : x ∈ S := (mem_filter.mp h).1
theorem four (h : x ∈ P S A) : (copies S A x).card = 4 := (mem_filter.mp h).2
theorem changePeak (hx : x ∈ P S A) (hy : y ∈ S) (e : A y = A x) : y ∈ P S A := by
  refine mem_filter.mpr ⟨hy,?_⟩
  unfold multiplicity
  rw [e]
  exact four hx

theorem several (h : 4 ≤ (S.image A).card) :
    ∃ p : Fin 4 → ι, (∀ i, p i ∈ S) ∧ Function.Injective (A ∘ p) := by
  obtain ⟨T,sub,n⟩ := exists_subset_card_eq h
  let e := (equivFinOfCardEq n).symm
  have h (i) : ∃ x ∈ S, A x = (e i).val := mem_image.mp (sub (e i).property)
  let p i := Classical.choose (h i)
  have spec (i) : p i ∈ S ∧ A (p i) = (e i).val := Classical.choose_spec (h i)
  refine ⟨p,fun i => (spec i).1,?_⟩
  intro i j r
  exact e.injective (Subtype.ext ((spec i).2.symm.trans (r.trans (spec j).2)))

variable (m : Model S R A 4)
include m

theorem chooseFour : ∃ p : Fin 4 → ι, (∀ i, p i ∈ P S A) ∧ Function.Injective (A ∘ p) := by
  apply several
  let D := P S A
  have h (t) (ht : t ∈ D.image A) : ∑ i ∈ D with A i = t, (1:ℕ) ≤ 4 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    rw [sum_const,smul_eq_mul,Nat.mul_one,← four hi]
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have l := sum_le_sum h
  rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem A hi),sum_const,smul_eq_mul,
    sum_const,smul_eq_mul] at l
  have v : 4*4 ≤ D.card := manyPeaks m
  unfold D at *
  omega

theorem reverse (hx : x ∈ P S A) (hy : y ∈ S) (d : A y ≠ A x) :
    G S A y x = copies S A x := by
  have n := pure m hx y hy d
  have l := (m.s x (mem hx)).half y hy n
  have q := (m.s y hy).half x (mem hx) (by rw [inter_comm]; exact n)
  rw [family m hx hy d] at l
  rw [inter_comm (A y) (A x)] at q
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by rw [e]⟩
  rw [four hx,G,inter_comm]
  omega

/-- Every other index meets the triple T exactly once, by the column sums. -/
theorem line (hx : x ∈ P S A) (hy : y ∈ S) (hz : z ∈ S)
    (d : A y ≠ A x) (e : A z ≠ A x) (ne : A x ∩ A z ≠ A x ∩ A y) :
    (A x ∩ A y ∩ A z).card = 1 := by
  let T := A x ∩ A y
  have n : T.card = 3 := pure m hx y hy d
  have a (r) (hr : r ∈ T) : load S A r = 16 := by
    have u := m.b.even r (m.b.inside _ (mem hx) ((mem_inter.mp hr).1))
    rw [m.n] at u
    unfold load
    omega
  have b := count S A T
  rw [sum_const_nat a,n] at b
  have f (i) (hi : i ∈ S) : 1 + (if A i = A x then 2 else 0) +
      (if A x ∩ A i = T then 2 else 0) ≤ (T ∩ A i).card := by
    by_cases eq : A i = A x
    · have nt : A x ≠ T := fun h => by
        have := m.b.len _ (mem hx); rw [h,n] at this; contradiction
      rw [eq,inter_self,ite_eq_left rfl,ite_eq_right nt,
        inter_eq_left.mpr (show T ⊆ A x from inter_subset_left),n]
    by_cases t : A x ∩ A i = T
    · rw [ite_eq_right eq,ite_eq_left t,inter_eq_left.mpr (t.symm.subset.trans inter_subset_right),n]
    rw [ite_eq_right eq,ite_eq_right t]
    exact card_pos.mpr (m.b.triple x y i (mem hx) hy hi)
  have p := (sum_eq_sum_iff_of_le f).mp (by
    rw [b,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,← sum_filter,
      sum_const,smul_eq_mul,sum_const,smul_eq_mul,m.n]
    have c := four hx
    have v : (group S A x T).card = 4 := family m hx hy d
    unfold copies at c
    unfold group at v
    rw [c,v])
  have l := p z hz
  rw [ite_eq_right e,ite_eq_right ne] at l
  exact l.symm

theorem uniqueMark (hx : x ∈ S) (hy : y ∈ P S A) (hz : z ∈ P S A)
    (xy : A x ≠ A y) (_xz : A x ≠ A z) (zy : A z ≠ A y) :
    A x ∩ A z ≠ A x ∩ A y := by
  intro e
  have h : z ∈ G S A x y := mem_filter.mpr ⟨mem hz,e⟩
  rw [reverse m hy hx xy] at h
  exact zy (mem_filter.mp h).2

theorem different (hx : x ∈ S) (hy : y ∈ P S A) (hz : z ∈ P S A)
    (xy : A x ≠ A y) (zy : A z ≠ A y) (xz : A x ≠ A z) :
    (A x ∩ A y ∩ (A x ∩ A z)).card = 1 := by
  have ne : A y ∩ A z ≠ A y ∩ A x := by
    intro e
    have h : x ∈ G S A y z := mem_filter.mpr ⟨hx,e.symm⟩
    rw [reverse m hz (mem hy) zy.symm] at h
    exact xz (mem_filter.mp h).2
  have eq : A x ∩ A y ∩ (A x ∩ A z) = A y ∩ A x ∩ A z := by
    ext; simp only [mem_inter]; grind
  rw [eq]; exact line m hy hx (mem hz) xy zy ne

theorem rigidPeak (hx : x ∈ S) (hy : y ∈ S) (light : multiplicity S A x < 4)
    (n : (A x ∩ A y).card = 3) (g : (G S A x y).card = 4) : y ∈ P S A := by
  have b := m.b
  have a := (m.s x hx).half y hy n
  have c := (m.s y hy).half x hx (by rw [inter_comm]; exact n)
  rw [inter_comm (A y)] at c
  unfold G at g
  let T := A x ∩ A y
  have lt : (copies S A x).card < (group S A y T).card := by
    change multiplicity S A x < (group S A y (A x ∩ A y)).card
    omega
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hz,yz⟩ := mem_filter.mp hz
  have zx : A z ≠ A x := fun e => ne (mem_filter.mpr ⟨hz,e⟩)
  have same (w) (hw : w ∈ group S A x T) : A w = A y := by
    obtain ⟨hw,xw⟩ := mem_filter.mp hw
    have xz : A x ∩ A z ≠ T := fun e => noTriangle b hx hy hz n rfl e yz
    have wz := sides b m.s hx hw n xw hz (yz.symm.subset.trans inter_subset_right) xz
    by_contra d
    have e : (A y ∪ A w) ∩ (A x ∪ A z) = T := by
      rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left,
        yz,wz,inter_comm (A w) (A x),xw,inter_comm (A y) (A x)]
      simp [T]
    have u := card_union_add_card_inter (A x) (A z)
    have v := card_union_add_card_inter (A y) (A w)
    have q := card_union_add_card_inter (A y ∪ A w) (A x ∪ A z)
    have l := card_le_card (union_subset (union_subset (b.inside y hy) (b.inside w hw))
      (union_subset (b.inside x hx) (b.inside z hz)))
    rw [b.len x hx,b.len z hz] at u
    rw [b.len y hy,b.len w hw] at v
    rw [e,show T.card = 3 from n] at q
    rw [b.rows] at l
    have := (m.s y hy).width w hw d
    have := (m.s x hx).width z hz zx
    omega
  have sub : group S A x T ⊆ copies S A y :=
    fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,same w hw⟩
  have low : 4 ≤ multiplicity S A y := g ▸ card_le_card sub
  have hi := maxMass b hy
  rw [m.n] at hi
  exact mem_filter.mpr ⟨hy,by omega⟩

theorem mates (hx : x ∈ S) (hy : y ∈ P S A) (d : A x ≠ A y) :
    (S.filter (fun z => A x ∩ A y ⊂ A x ∩ A z)).card = 4 := by
  classical
  let T := A x ∩ A y
  have h := (m.s x hx).half y (mem hy) (by rw [inter_comm]; exact pure m hy x hx d)
  have e : holders S A T = group S A x T ∪ (S.filter fun z => T ⊂ A x ∩ A z) := by
    ext z
    simp only [holders,group,mem_filter,mem_union]
    constructor
    · rintro ⟨hz,t⟩
      have sub : T ⊆ A x ∩ A z := subset_inter inter_subset_left t
      by_cases eq : A x ∩ A z = T
      · exact .inl ⟨hz,eq⟩
      exact .inr ⟨hz,⟨sub,fun h => eq (Subset.antisymm h sub)⟩⟩
    rintro (⟨hz,r⟩|⟨hz,r⟩)
    · exact ⟨hz,r.symm.subset.trans inter_subset_right⟩
    exact ⟨hz,r.1.trans inter_subset_right⟩
  have dis : Disjoint (group S A x T) (S.filter fun z => T ⊂ A x ∩ A z) :=
    disjoint_left.mpr fun z hz hw => (mem_filter.mp hw).2.2 (mem_filter.mp hz).2.subset
  have q : (G S A x y).card = 4 := by rw [reverse m hy hx d,four hy]
  change 2*(group S A x T).card = (holders S A T).card at h
  rw [e,card_union_of_disjoint dis] at h
  unfold T at h
  unfold G at q
  omega

end LeapsInBounds.Proofs.QuadPeak
