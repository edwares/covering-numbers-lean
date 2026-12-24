module
public import LeapsInBounds.Proofs.QuadMask
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Lower and upper estimates for the total integer certificate cost. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTable
open Finset QuadTrace QuadPure

variable {ι α : Type} [DecidableEq α] {S : Finset ι} {R : Finset α}
  {A : ι → Finset α} {x y : ι} {f : ℕ → α} {r : Row} {t : ℕ}

theorem zEq {β : Type} {D : Finset β} {a b : β → ℤ}
    (h : ∀ i ∈ D, a i ≤ b i) (rev : (∑ i ∈ D, b i) ≤ ∑ i ∈ D, a i) :
    ∀ i ∈ D, a i = b i := by
  classical
  intro i hi
  by_contra ne
  have h' (j) (hj : j ∈ D) : a j + (if j = i then 1 else 0) ≤ b j := by
    have := h j hj
    split
    · rename_i e; subst j; omega
    omega
  have := sum_le_sum h'
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left hi] at this
  omega

structure Valid (r : Row) : Prop where
  small (t : ℕ) : t ∈ r.ts → t ∈ triples
  nodup : r.ts.Nodup
  axesY (a : ℕ × ℤ) : a ∈ r.y → a.1 ∈ axes
  four (c : ℕ × ℕ) : c ∈ r.cuts → c.1 < 128 ∧ wt c.1 = 4
  norm (t : ℕ) : t ∈ r.ts → ((r.terms t).map Prod.snd).sum = r.d
  atSmall (t : ℕ) : t ∈ r.ts → r.validAt t = true
  atBig (t : ℕ) : t ∈ big → fits r.ts t = true → r.validAt t = true
  gap : if r.sharp then r.d = 1 ∧ r.base = 0
        else 0 < 66*r.base + ((127 :: r.ts).map fun t => r.cost t - r.base).sum

theorem validSpec (h : r.valid = true) : Valid r := by
  unfold Row.valid at h
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq,
    beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,l⟩,k⟩ := h
  refine ⟨a,b,c,d,e,g,?_,?_⟩
  · intro i hi h
    exact (l i hi).resolve_left (by simp [h])
  split at k <;> simp_all

theorem uniform (D : Finset ι) (P : ι → Prop) [DecidablePred P] (z : ℤ) :
    (∑ i ∈ D, if P i then z else 0) = ((D.filter P).card:ℤ)*z := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]

def total (S : Finset ι) (A : ι → Finset α) (f : ℕ → α) (r : Row) :=
  ∑ y ∈ S, r.cost (code f (A y))

variable (c : Context S R A x f r)
include c

theorem Context.size (Y : Finset α) : wt (code f Y) = (A x ∩ Y).card := by
  rw [← c.c.len (c.b.len x c.hx),c.c.decode]

theorem Context.atY (hy : y ∈ S) : r.validAt (code f (A y)) = true := by
  have v := validSpec c.ok
  by_cases n : (A x ∩ A y).card = 3
  · exact v.atSmall _ (c.complete y hy n)
  have l := c.b.pair x y c.hx hy
  exact v.atBig _ ((isBig (codeLt _ _)).mpr (by rw [c.size]; omega))
    (meets c.b c.hx c.c hy c.seen)

theorem Context.base (y) (hy : y ∈ S) : r.base ≤ r.cost (code f (A y)) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (c.atY hy)).1

theorem Context.lower (hn : total S A f r ≤ 0) :
    r.sharp = true ∧ r.d = 1 ∧ ∀ y ∈ S, r.cost (code f (A y)) = 0 := by
  classical
  have v := validSpec c.ok
  have gap := v.gap
  unfold total at hn
  split at gap
  · rename_i e
    refine ⟨e,gap.1,?_⟩
    have b (y) (hy : y ∈ S) := gap.2 ▸ c.base y hy
    exact fun y hy => (zEq (a := fun _ => 0) b (by rw [sum_const_zero]; exact hn) y hy).symm
  have b := sum_le_sum c.base
  rw [sum_const,nsmul_eq_mul] at b
  have n : 0 < S.card := card_pos.mpr ⟨x,c.hx⟩
  have base : r.base ≤ 0 := by
    by_contra z
    have := Int.mul_pos (show (0:ℤ) < S.card by omega) (show 0 < r.base by omega)
    omega
  let E := (127 :: r.ts).toFinset
  let g := fun y => code f (A y)
  let p := fun t => r.cost t - r.base
  have sub : E ⊆ S.image g := by
    intro t ht
    rcases List.mem_cons.mp (List.mem_toFinset.mp ht) with rfl | h
    · exact mem_image.mpr ⟨x,c.hx,c.c.full⟩
    exact mem_image.mpr (c.seen t h)
  have pos (t) (ht : t ∈ S.image g) : 0 ≤ p t := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact sub_nonneg.mpr (c.base y hy)
  have nodup : (127 :: r.ts).Nodup := List.nodup_cons.mpr ⟨fun h =>
    (by decide : 127 ∉ triples) (v.small _ h),v.nodup⟩
  have lo := sum_le_sum_of_subset_of_nonneg sub (f := p) (fun t ht _ => pos t ht)
  have hi (t) (ht : t ∈ S.image g) : p t ≤ ∑ y ∈ S with g y = t, p (g y) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact single_le_sum (fun w hw => pos _ (mem_image_of_mem g (mem_filter.mp hw).1))
      (mem_filter.mpr ⟨hy,rfl⟩)
  have ub := lo.trans (sum_le_sum hi)
  rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi)] at ub
  unfold E at ub
  rw [List.sum_toFinset p nodup] at ub
  unfold p g at ub
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ub
  have top := c.hn
  have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 66-(S.card:ℤ) by omega) base
  rw [sub_mul] at this
  omega

omit c in
theorem listSum {β : Type} (l : List β) (g : ι → β → ℤ) :
    (∑ i ∈ S, (l.map (g i)).sum) = (l.map fun t => ∑ i ∈ S, g i t).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

omit c in
theorem listNonpos {β : Type} {l : List β} {g : β → ℤ}
    (h : ∀ t ∈ l, g t ≤ 0) : (l.map g).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonpos (h _ List.mem_cons_self) (ih (fun t ht => h _ (List.mem_cons_of_mem _ ht)))

theorem Context.prices (a) (ha : a ∈ r.y) :
    (∑ y ∈ S, price (code f (A y)) a) = 0 := by
  have i := (validSpec c.ok).axesY a ha
  have e (y) (_ : y ∈ S) : price (code f (A y)) a =
      (if f a.1 ∈ A y then 2*a.2 else 0) - a.2 := by
    have := codeBit f (A y) i
    unfold price
    by_cases h : code f (A y) &&& a.1 = 0
    · rw [ite_eq_left h,ite_eq_right (fun m => this.mpr m h)]; omega
    rw [ite_eq_right h,ite_eq_left (this.mp h)]; omega
  rw [sum_congr rfl e,sum_sub_distrib,uniform,sum_const,nsmul_eq_mul,
    ← c.b.even _ (c.b.inside x c.hx (c.c.axis i)),Int.natCast_mul]
  grind

theorem Context.exactGroup (ht : t < 128) :
    S.filter (fun y => code f (A y) = t) = group S A x (read f t) := by
  ext y
  simp only [group,mem_filter,c.c.eq (c.b.len x c.hx) ht]

theorem Context.charges (a) (ha : a ∈ r.cuts) :
    (∑ y ∈ S, charge (code f (A y)) a) ≤ 0 := by
  obtain ⟨ht,n⟩ := (validSpec c.ok).four a ha
  have bound := fourTrace c.b c.hx (read f a.1) ((c.c.len (c.b.len x c.hx) a.1).trans n)
  have e : (S.filter (fun y => code f (A y) = 127)).card = multiplicity S A x := by
    have l : read f 127 = A x := by rw [← c.c.full,c.c.decode,inter_self]
    rw [c.exactGroup (by decide),l]
    unfold multiplicity
    congr 1
    ext y
    simp only [group,mem_filter,and_congr_right_iff]
    intro hy
    rw [inter_eq_left]
    exact ⟨fun s => (eq_of_subset_of_card_le s (by rw [c.b.len y hy,c.b.len x c.hx])).symm,
      fun eq => eq.symm.subset⟩
  unfold charge
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,uniform,uniform,c.exactGroup ht,e,
      sum_const,nsmul_eq_mul]
  exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)

theorem Context.adjust :
    total S A f r ≤ 2 * ∑ y ∈ S, r.linear (code f (A y)) := by
  have zero : (r.y.map fun a => ∑ y ∈ S, price (code f (A y)) a).sum = 0 := by
    have eq : (r.y.map fun a => ∑ y ∈ S, price (code f (A y)) a) = r.y.map (fun _ => (0:ℤ)) :=
      List.map_congr_left c.prices
    rw [eq]
    simp
  have l := listNonpos c.charges
  unfold total Row.cost
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,
    listSum r.y (fun y => price (code f (A y))),
    listSum r.cuts (fun y => charge (code f (A y))),zero]
  omega

end LeapsInBounds.Proofs.QuadTable
