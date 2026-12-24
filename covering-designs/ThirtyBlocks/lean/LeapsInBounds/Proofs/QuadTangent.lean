module
public import LeapsInBounds.Proofs.QuadCost
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Sum tangent inequalities, after clearing all denominators. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTable
open Finset QuadTrace QuadPure

variable {ι α : Type} [DecidableEq α] {S : Finset ι} {R : Finset α}
  {A : ι → Finset α} {x y : ι} {f : ℕ → α} {r : Row} {t : ℕ}

def gain (g u : ℤ) (a : ℕ × ℕ) :=
  (a.2:ℤ) * (g*(64*(a.1:ℤ)-256) - u*(2*(a.1:ℤ)*a.1))

def value (g u F : ℤ) := g * (F * (2*g-u))

theorem square (z : ℤ) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem envelope {g u F M : ℤ} (hf : 0 ≤ F) (eq : F*u = M) (l : Mix) :
    M * (l.map (gain g u)).sum ≤ 256 * ((l.map Prod.snd).sum:ℕ) * value g u F := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have term : M * gain g u a ≤ 256*(a.2:ℤ)*value g u F := by
      have z := Int.mul_nonneg (Int.mul_nonneg hf (show (0:ℤ) ≤ a.2 by omega))
        (square (16*g-(a.1:ℤ)*u))
      have e : 256*(a.2:ℤ)*value g u F - M * gain g u a =
          2 * (F*(a.2:ℤ)*((16*g-(a.1:ℤ)*u)*(16*g-(a.1:ℤ)*u))) := by
        rw [← eq]
        unfold value gain
        grind
      omega
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.natCast_add,
      mul_add,mul_add,add_mul]
    exact add_le_add term ih

theorem tight {g u F M : ℤ} (hf : 0 < F) (eq : F*u = M)
    (h : M * gain g u (8,1) = 256 * value g u F) : 2*g = u := by
  have e : 256 * value g u F - M * gain g u (8,1) = F*(128*((2*g-u)*(2*g-u))) := by
    rw [← eq]
    unfold value gain
    dsimp only
    grind
  rw [h,sub_self] at e
  have n := Int.eq_zero_or_eq_zero_of_mul_eq_zero e.symm
  have a := n.resolve_left (by omega)
  have l : (2*g-u)*(2*g-u) = 0 := by omega
  have := Int.eq_zero_or_eq_zero_of_mul_eq_zero l
  omega

def gSize (S : Finset ι) (A : ι → Finset α) (x : ι) (f : ℕ → α) (t : ℕ) : ℤ :=
  (group S A x (read f t)).card

def uSize (S : Finset ι) (A : ι → Finset α) (f : ℕ → α) (t : ℕ) : ℤ :=
  (holders S A (read f t)).card

def part (S : Finset ι) (A : ι → Finset α) (x : ι) (f : ℕ → α) (t : ℕ) : ℤ :=
  value (gSize S A x f t) (uSize S A f t) (scale S A (read f t))

def lin (S : Finset ι) (A : ι → Finset α) (x : ι) (f : ℕ → α) (r : Row) (t : ℕ) :=
  ((r.terms t).map (gain (gSize S A x f t) (uSize S A f t))).sum

variable (c : Context S R A x f r)
include c

theorem Context.factor (ht : t ∈ r.ts) :
    (scale S A (read f t):ℤ) * uSize S A f t = Nat.factorial 66 := by
  obtain ⟨y,hy,rfl⟩ := c.seen t ht
  unfold uSize
  rw [← Int.natCast_mul]
  exact congrArg (fun a : ℕ => (a:ℤ))
    (scaled c.hn _ ⟨y,mem_filter.mpr ⟨hy,by rw [c.c.decode]; exact inter_subset_right⟩⟩)

theorem Context.term (ht : t ∈ r.ts) (a : ℕ × ℕ) :
    (∑ y ∈ S, tangent (code f (A y)) t a) =
      gain (gSize S A x f t) (uSize S A f t) a := by
  have lt := below ((validSpec c.ok).small t ht)
  have sub : S.filter (fun y => code f (A y) &&& t = t) = holders S A (read f t) := by
    ext; simp only [holders,mem_filter,contain lt]
  unfold tangent
  rw [← mul_sum,sum_sub_distrib,uniform,uniform,c.exactGroup lt,sub]
  rfl

theorem Context.linSum :
    (∑ y ∈ S, r.linear (code f (A y))) = ∑ t ∈ r.ts.toFinset, lin S A x f r t := by
  have v := validSpec c.ok
  by_cases h : r.d = 0
  · simp [Row.linear,lin,Row.terms,h]
  simp only [Row.linear,h,ite_false]
  rw [listSum r.ts (fun y t => ((r.terms t).map (tangent (code f (A y)) t)).sum),
    List.sum_toFinset _ v.nodup]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [listSum (r.terms t) (fun y => tangent (code f (A y)) t)]
  unfold lin
  rw [show (fun a => ∑ y ∈ S, tangent (code f (A y)) t a) =
    gain (gSize S A x f t) (uSize S A f t) from funext (c.term ht)]

theorem Context.partSum :
    localScore S A x = ∑ t ∈ r.ts.toFinset, part S A x f t := by
  let D := r.ts.toFinset
  let z := fun t => (scale S A (read f t):ℤ) * (2*gSize S A x f t - uSize S A f t)
  have e (y) (hy : y ∈ S) : score S A (scale S A) x y =
      ∑ t ∈ D, if code f (A y) = t then z t else 0 := by
    rw [sum_ite_eq]
    have iff : code f (A y) ∈ D ↔ (A x ∩ A y).card = 3 := by
      unfold D
      rw [List.mem_toFinset]
      refine ⟨fun h => ?_,c.complete y hy⟩
      rw [← c.size,(isTriple (codeLt _ _)).mp ((validSpec c.ok).small _ h)]
    simp only [score,z,gSize,uSize,c.c.decode,iff]
  unfold localScore
  rw [sum_congr rfl e,sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [uniform,c.exactGroup (below ((validSpec c.ok).small _ (List.mem_toFinset.mp ht)))]
  rfl

end LeapsInBounds.Proofs.QuadTable
