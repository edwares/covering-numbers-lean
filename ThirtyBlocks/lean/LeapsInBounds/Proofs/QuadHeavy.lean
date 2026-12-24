module
public import LeapsInBounds.Proofs.QuadPencil
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Realize both partitions through a common position using two peak
    supports, with no tacit common choice of labels in different links. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadHeavy
open Finset QuadTrace QuadPure QuadMax QuadAlign QuadPeak QuadPencil

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {R : Rows}
  {A : ι → Rows} {x y : ι} {p : Idx → ι} {i j l : Idx} {r : Row}

structure View (S : Finset ι) (R : Rows) (A : ι → Rows) (x : ι) (p : Idx → ι) : Prop where
  m : Model S R A 4
  peak : x ∈ P S A
  inj : Function.Injective p
  im : univ.image p = S \ copies S A x

abbrev X (A : ι → Rows) (p : Idx → ι) : Map := fun i => A (p i)
abbrev C (A : ι → Rows) (x : ι) (p : Idx → ι) : Map := fun i => A x ∩ A (p i)

variable (v : View S R A x p)
include v

theorem View.hx : x ∈ S := QuadPeak.mem v.peak

theorem View.out (i) : p i ∈ S ∧ A (p i) ≠ A x := by
  have h := mem_image_of_mem p (mem_univ i)
  rw [v.im] at h
  obtain ⟨h,n⟩ := mem_sdiff.mp h
  exact ⟨h,fun e => n (mem_filter.mpr ⟨h,e⟩)⟩

theorem View.ps (i) : p i ∈ S := (v.out i).1
theorem View.ne (i) : A (p i) ≠ A x := (v.out i).2

theorem View.three (i) : (C A x p i).card = 3 := pure v.m v.peak _ (v.ps i) (v.ne i)

omit [DecidableEq ι] v in
theorem notSame (h : C A x p j ≠ C A x p i) : A (p j) ≠ A (p i) :=
  fun e => h (congrArg (fun t => A x ∩ t) e)

theorem View.fano (i j) (ne : C A x p j ≠ C A x p i) :
    (C A x p i ∩ C A x p j).card = 1 := by
  have e : C A x p i ∩ C A x p j = A x ∩ A (p i) ∩ A (p j) := by
    ext; simp only [C,mem_inter]; grind
  rw [e]; exact line v.m v.peak (v.ps i) (v.ps j) (v.ne i) (v.ne j) ne

theorem View.transferGroup (a : ι) (ha : a ∈ P S A) (j) (diff : A (p j) ≠ A a)
    (miss : A a ∩ A x ≠ A a ∩ A (p j)) :
    (fibre (fun i => A a ∩ A (p i)) (A a ∩ A (p j))).card = 4 := by
  unfold fibre
  rw [transfer v.inj v.im (fun z => A a ∩ A z = A a ∩ A (p j))]
  have e : ((S \ copies S A x).filter fun z => A a ∩ A z = A a ∩ A (p j)) = G S A a (p j) := by
    ext z
    simp only [mem_filter,mem_sdiff,copies,G,group]
    constructor
    · rintro ⟨⟨h,_⟩,g⟩; exact ⟨h,g⟩
    rintro ⟨h,g⟩
    exact ⟨⟨h,fun t => miss (by rw [← t.2]; exact g)⟩,g⟩
  rw [e]
  exact family v.m ha (v.ps j) diff

theorem View.fourC (i) : (fibre (C A x p) (C A x p i)).card = 4 := by
  apply v.transferGroup x v.peak i (v.ne i)
  intro e
  have n := v.three i
  unfold C at n
  rw [← e,inter_self,v.m.b.len _ v.hx] at n
  contradiction

theorem View.load (r) (hr : r ∈ A x) : (through (C A x p) r).card = 12 := by
  unfold through C
  simp only [mem_inter,hr,true_and]
  rw [transfer v.inj v.im (fun z => r ∈ A z)]
  have e : ((S \ copies S A x).filter fun z => r ∈ A z) =
      (S.filter fun z => r ∈ A z) \ copies S A x := by ext; simp; grind
  have s : copies S A x ⊆ S.filter (fun z => r ∈ A z) := by
    intro z hz
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,by rw [eq]; exact hr⟩
  rw [e,card_sdiff_of_subset s,four v.peak]
  have l := v.m.b.even r (v.m.b.inside _ v.hx hr)
  rw [v.m.n] at l
  omega

theorem View.first : ∃ i j, p i ∈ P S A ∧ p j ∈ P S A ∧ C A x p i ≠ C A x p j := by
  have lower := manyPeaks v.m
  have a : (copies S A x).card < (P S A).card := by
    rw [four v.peak]; unfold P; omega
  obtain ⟨y,hy,yn⟩ := exists_mem_notMem_of_card_lt_card a
  have c : (copies S A x ∪ copies S A y).card < (P S A).card := by
    have h := card_union_le (copies S A x) (copies S A y)
    rw [four v.peak,four hy] at h
    unfold P; omega
  obtain ⟨z,hz,zn⟩ := exists_mem_notMem_of_card_lt_card c
  have u : y ∈ univ.image p := by rw [v.im]; exact mem_sdiff.mpr ⟨QuadPeak.mem hy,yn⟩
  have w : z ∈ univ.image p := by rw [v.im]; exact mem_sdiff.mpr ⟨QuadPeak.mem hz,fun h => zn (mem_union_left _ h)⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  obtain ⟨j,_,rfl⟩ := mem_image.mp w
  have ne : A (p j) ≠ A (p i) :=
    fun e => zn (mem_union_right _ (mem_filter.mpr ⟨v.ps j,e⟩))
  exact ⟨i,j,hy,hz,(uniqueMark v.m v.hx hy hz (v.ne i).symm (v.ne j).symm ne).symm⟩

theorem View.full (i) (h : ∀ j, C A x p j = C A x p i → X A p j = X A p i) :
    p i ∈ P S A := by
  have sub : (fibre (C A x p) (C A x p i)).image p ⊆ copies S A (p i) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨v.ps j,h j (inFibre.mp hj)⟩
  have l := card_le_card sub
  rw [card_image_of_injective _ v.inj,v.fourC] at l
  have b := maxMass v.m.b (v.ps i)
  rw [v.m.n] at b
  change 4 ≤ multiplicity S A (p i) at l
  exact mem_filter.mpr ⟨v.ps i,by omega⟩

theorem View.other (i j) (h : C A x p j ≠ C A x p i) :
    A (p i) ∩ A x ≠ D (X A p) i j := by
  intro e
  have s : C A x p i ⊆ C A x p j := by
    apply subset_inter inter_subset_left
    have a : A x ∩ A (p i) = A (p i) ∩ A (p j) := (inter_comm _ _).trans e
    exact a.subset.trans inter_subset_right
  exact h (eq_of_subset_of_card_le s (by rw [v.three,v.three])).symm

theorem View.alt (i r j) (mi : p i ∈ P S A) (hi : r ∈ C A x p i)
    (hj : j ∈ H (C A x p) i r) :
    (fibre (D (X A p) i) (D (X A p) i j)).card = 4 ∧
      fibre (D (X A p) i) (D (X A p) i j) ⊆ H (C A x p) i r := by
  obtain ⟨rj,ne⟩ := hmem.mp hj
  refine ⟨v.transferGroup _ mi j (notSame ne) (v.other i j ne),?_⟩
  intro l hl
  have a : A (p i) ∩ A (p l) = A (p i) ∩ A (p j) := inFibre.mp hl
  have t : r ∈ A (p i) ∩ A (p l) := a.symm ▸ mem_inter.mpr
    ⟨(mem_inter.mp hi).2,(mem_inter.mp rj).2⟩
  refine hmem.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp t).2⟩,?_⟩
  intro e
  have g : p l ∈ G S A x (p i) := mem_filter.mpr ⟨v.ps l,e⟩
  rw [reverse v.m mi v.hx (v.ne i).symm] at g
  have n := pure v.m mi _ (v.ps j) (notSame ne)
  rw [← a,(mem_filter.mp g).2,inter_self,v.m.b.len _ (v.ps i)] at n
  contradiction

theorem View.meet (i r j l) (mi : p i ∈ P S A) (hi : r ∈ C A x p i)
    (hj : j ∈ H (C A x p) i r) (hl : l ∈ H (C A x p) i r)
    (ne : D (X A p) i j ≠ D (X A p) i l) :
    X A p j ∩ X A p l ∩ X A p i ⊆ {r} := by
  obtain ⟨rj,dj⟩ := hmem.mp hj
  obtain ⟨rl,dl⟩ := hmem.mp hl
  have h := line v.m mi (v.ps j) (v.ps l) (notSame dj) (notSame dl) ne.symm
  have s : {r} ⊆ A (p i) ∩ A (p j) ∩ A (p l) :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inter.mpr
      ⟨(mem_inter.mp hi).2,(mem_inter.mp rj).2⟩,(mem_inter.mp rl).2⟩)
  have u := eq_of_subset_of_card_le s (by rw [h,card_singleton])
  unfold X
  rw [inter_comm,← inter_assoc,← u]

theorem View.joint (i r j l) (mi : p i ∈ P S A) (_hi : r ∈ C A x p i)
    (hj : j ∈ H (C A x p) i r) (_hl : l ∈ H (C A x p) i r)
    (e : C A x p j = C A x p l) (g : D (X A p) i j = D (X A p) i l) :
    X A p j = X A p l := by
  by_contra ne
  have d := (hmem.mp hj).2
  have sub : C A x p j ∪ D (X A p) i j ⊆ A (p l) ∩ A (p j) :=
    union_subset (subset_inter (e.subset.trans inter_subset_right) inter_subset_right)
      (subset_inter (g.subset.trans inter_subset_right) inter_subset_right)
  have up := (card_le_card sub).trans ((v.m.s _ (v.ps l)).width _ (v.ps j) ne)
  have eq : C A x p j ∩ D (X A p) i j = C A x p i ∩ C A x p j := by
    ext; simp only [C,X,D,mem_inter]; grind
  have k := card_union_add_card_inter (C A x p j) (D (X A p) i j)
  have len : (D (X A p) i j).card = 3 := pure v.m mi _ (v.ps j) (notSame d)
  rw [eq,v.fano i j d,v.three,len] at k
  omega

theorem View.board : Board (X A p) (C A x p) (A x) (fun i => p i ∈ P S A) := by
  refine ⟨v.m.b.len _ v.hx,fun _ => inter_subset_left,v.three,v.fourC,v.load,v.fano,
    ?_,v.first,?_,v.full,?_,v.alt,v.meet,v.joint⟩
  · intro i j h
    exact (v.m.s _ (v.ps i)).width _ (v.ps j) (notSame h.symm)
  · intro i j mi h
    have g : p j ∈ G S A x (p i) := mem_filter.mpr ⟨v.ps j,h⟩
    rw [reverse v.m mi v.hx (v.ne i).symm] at g
    exact (mem_filter.mp g).2
  intro i j mi h
  exact (pure v.m mi _ (v.ps j) (notSame h)).le

omit v in
theorem heavy (m : Model S R A 4) (hx : x ∈ P S A) (hp : Function.Injective p)
    (out : ∀ i, p i ∈ S ∧ A (p i) ≠ A x) :
    Nonempty (Heavy (X A p) (C A x p) (A x)) := by
  have e : univ.image p = S \ copies S A x := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      exact fun i _ => mem_sdiff.mpr ⟨(out i).1,fun h => (out i).2 (mem_filter.mp h).2⟩
    rw [card_sdiff_of_subset (show copies S A x ⊆ S from filter_subset _ _),
      m.n,four hx,card_image_of_injective _ hp,card_univ,Fintype.card_fin]
  exact build (View.board (p := p) ⟨m,hx,hp,e⟩)

end LeapsInBounds.Proofs.QuadHeavy
