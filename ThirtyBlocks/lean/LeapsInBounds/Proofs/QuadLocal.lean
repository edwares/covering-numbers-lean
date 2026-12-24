module
public import LeapsInBounds.Proofs.QuadTree
public import LeapsInBounds.Proofs.QuadTangent
public import LeapsInBounds.Proofs.QuadShort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Apply the seven-position proof to every anchor of a low link. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTable
open Finset QuadTrace QuadPure

variable {ι α : Type} [DecidableEq α] {S : Finset ι} {R : Finset α}
  {A : ι → Finset α} {x y : ι} {f : ℕ → α} {r : Row} {t : ℕ}

theorem large : (0:ℤ) < Nat.factorial 66 := by have := Nat.factorial_pos 66; omega

variable (c : Context S R A x f r)
include c

theorem Context.localBound (t) (ht : t ∈ r.ts.toFinset) :
    (Nat.factorial 66:ℤ)*lin S A x f r t ≤ 256*(r.d:ℤ)*part S A x f t := by
  have e := List.mem_toFinset.mp ht
  have h := envelope (g := gSize S A x f t) (by omega) (c.factor e) (r.terms t)
  rw [(validSpec c.ok).norm _ e] at h
  exact h

theorem Context.zero (hn : localScore S A x ≤ 0) :
    localScore S A x = 0 ∧ r.sharp = true ∧ (∀ y ∈ S, r.cost (code f (A y)) = 0) ∧
      ∀ y ∈ S, (A x ∩ A y).card = 3 →
        2*(group S A x (A x ∩ A y)).card = (holders S A (A x ∩ A y)).card := by
  have h := sum_le_sum c.localBound
  rw [← mul_sum,← mul_sum,← c.partSum,← c.linSum] at h
  have neg := h.trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hn)
  have lo := Int.nonpos_of_mul_nonpos_right neg large
  have a := c.adjust
  obtain ⟨sharp,d,cost⟩ := c.lower (by omega)
  have z : total S A f r = 0 := by unfold total; exact sum_eq_zero cost
  have eq : (∑ y ∈ S, r.linear (code f (A y))) = 0 := by omega
  rw [eq,mul_zero,d] at h
  have e : localScore S A x = 0 := by omega
  refine ⟨e,sharp,cost,?_⟩
  have same := zEq c.localBound (by
    rw [← mul_sum,← mul_sum,← c.partSum,← c.linSum,eq,e,mul_zero,mul_zero])
  intro y hy n
  have ht := c.complete y hy n
  have q := same _ (List.mem_toFinset.mpr ht)
  simp only [lin,Row.terms,d,show (1:ℕ) ≠ 0 by decide,ite_false,ite_true,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Int.natCast_one,mul_one,part] at q
  have hp : 0 < (scale S A (read f (code f (A y))):ℤ) := by
    have p := c.factor ht
    have pos := large
    by_contra h
    have v : (scale S A (read f (code f (A y))):ℤ) = 0 := by omega
    rw [v,zero_mul] at p
    omega
  have l := tight hp (c.factor ht) q
  unfold gSize uSize at l
  rw [c.c.decode] at l
  omega

theorem Context.finish : Test S A x := by
  by_cases pos : 0 < localScore S A x
  · exact Or.inl pos
  obtain ⟨eq,sharp,cost,half⟩ := c.zero (by omega)
  have atY (y) (hy : y ∈ S) : code f (A y) = 127 ∨ (A x ∩ A y).card = 3 ∨
      ((A x ∩ A y).card = 4 ∧ ∃ t ∈ r.ts, code f (A y) &&& t = t) := by
    have p := (Bool.and_eq_true_iff.mp (c.atY hy)).2
    simpa [sharp,cost y hy,c.size,Bool.or_eq_true,List.any_eq_true,or_assoc] using p
  refine Or.inr ⟨eq,?_,?_,half⟩
  · intro y hy ne
    rcases atY y hy with a|b|⟨b,_⟩
    · have e := c.c.decode (A y)
      rw [a,← c.c.full,c.c.decode,inter_self] at e
      exact False.elim (ne (eq_of_subset_of_card_le (inter_eq_left.mp e.symm)
        (by rw [c.b.len x c.hx,c.b.len y hy])).symm)
    · omega
    omega
  intro z hz n
  have nz : code f (A z) ≠ 127 := by
    intro h
    have l := c.size (A z)
    rw [n,h] at l
    exact (by decide : wt 127 ≠ 4) l
  obtain ⟨_,t,ht,h⟩ := ((atY z hz).resolve_left nz).resolve_left (by omega)
  obtain ⟨y,hy,rfl⟩ := c.seen _ ht
  refine ⟨y,hy,?_,?_⟩
  · rw [← c.size]; exact (isTriple (codeLt _ _)).mp ((validSpec c.ok).small _ ht)
  have l := (contain (codeLt _ _)).mp h
  rw [c.c.decode] at l
  exact l

omit c in
theorem localTests : QuadShort.LocalTests := by
  intro ι α inst S R A b hn x hx
  exact viaRows covered b hn hx (fun _ _ ctx => ctx.finish)

end LeapsInBounds.Proofs.QuadTable
