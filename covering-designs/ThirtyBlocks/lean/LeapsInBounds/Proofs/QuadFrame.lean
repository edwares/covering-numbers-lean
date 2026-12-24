module
public import LeapsInBounds.Proofs.QuadBridge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! An integral sum of squares on the 29 block positions. No link structure is assumed. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadFrame
open Finset LeapsInBounds.CoveringDesign QuadLower

variable {v k : ℕ} {B : Finset (Finset (Fin v))}

def middle (B : Finset (Finset (Fin v))) :=
  univ.filter (fun x => mult B {x} = 15)

/-- Keep the full penalty for points of degree at least 16. -/
theorem census (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B) :
    16*v ≤ B.card*k + 2*(low B).card + (middle B).card := by
  have h (x : Fin v) (_ : x ∈ univ) :
      16 ≤ mult B {x} + 2*(if mult B {x} = 14 then 1 else 0) +
        (if mult B {x} = 15 then 1 else 0) := by
    have := deg hv hk hB x
    split <;> split <;> omega
  have a := extendCount hB ∅
  simp only [sdiff_empty, insert_empty_eq, card_empty, Nat.sub_zero] at a
  rw [show mult B ∅ = B.card by simp [mult]] at a
  have e := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,← card_filter,a,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Nat.mul_comm v] at e
  exact e

private def sign (a : Finset (Fin v)) (x : Fin v) : ℤ := if x ∈ a then 1 else -1

private def dot (B : Finset (Finset (Fin v))) (x y : Fin v) :=
  ∑ a ∈ B, sign a x * sign a y

private def frame (S a b : Finset (Fin v)) := ∑ x ∈ S, sign a x * sign b x

private theorem sdiag (a : Finset (Fin v)) (x : Fin v) : sign a x * sign a x = 1 := by
  unfold sign; split <;> decide

private theorem col (B : Finset (Finset (Fin v))) (x : Fin v) :
    ∑ a ∈ B, sign a x = 2 * (mult B {x} : ℤ) - B.card := by
  have e (a : Finset (Fin v)) :
      sign a x = 2 * (if ({x} : Finset _) ⊆ a then (1:ℤ) else 0) - 1 := by
    by_cases h : x ∈ a <;> simp [sign,h]
  simp only [e, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one, mult]

private theorem dot_eq (B : Finset (Finset (Fin v))) (x y : Fin v) :
    dot B x y = 4 * (mult B {y,x} : ℤ) - 2 * mult B {x} - 2 * mult B {y} + B.card := by
  have e (a : Finset (Fin v)) :
      sign a x * sign a y = 4*(if ({y,x} : Finset _) ⊆ a then (1:ℤ) else 0) -
        2*(if ({x} : Finset _) ⊆ a then (1:ℤ) else 0) -
        2*(if ({y} : Finset _) ⊆ a then (1:ℤ) else 0) + 1 := by
    by_cases hx : x ∈ a <;> by_cases hy : y ∈ a <;> simp [sign,insert_subset_iff,hx,hy]
  simp only [dot,e,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_const,
    nsmul_eq_mul,mul_one,mult]

private theorem moment (B : Finset (Finset (Fin v))) (S : Finset (Fin v)) (d : ℕ)
    (h : ∀ x ∈ S, mult B {x} = d) (hd : (2*(d:ℤ)-B.card)*(2*d-B.card) = 1) :
    ∑ a ∈ B, ∑ b ∈ B, frame S a b = (S.card : ℤ) := by
  unfold frame
  simp only [sum_comm (s := B) (t := S), ← mul_sum, ← sum_mul]
  have e (x : Fin v) (hx : x ∈ S) :
      (∑ a ∈ B, sign a x) * (∑ a ∈ B, sign a x) = 1 := by rw [col, h x hx, hd]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul,mul_one]

private theorem swap (B : Finset (Finset (Fin v))) (S T : Finset (Fin v)) :
    ∑ a ∈ B, ∑ b ∈ B, frame S a b * frame T a b =
    ∑ x ∈ S, ∑ y ∈ T, dot B x y * dot B x y := by
  unfold frame dot
  simp only [sum_mul_sum]
  simp only [sum_comm (s := B) (t := S), sum_comm (s := B) (t := T)]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  grind

private theorem lowSq (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card = 29) :
    ∑ x ∈ low B, ∑ y ∈ low B, dot B x y * dot B x y =
      ((low B).card : ℤ) * (840 + (low B).card) := by
  have line (x : Fin v) (hx : x ∈ low B) :
      ∑ y ∈ low B, dot B x y * dot B x y = (840:ℤ) + (low B).card := by
    have pt (y : Fin v) (hy : y ∈ low B) :
        dot B x y * dot B x y = (if y = x then (840:ℤ) else 0) + 1 := by
      by_cases e : y = x
      · subst y
        simp only [dot,sdiag,sum_const,nsmul_eq_mul,hb,ite_true]
        decide
      rw [dot_eq, tight hv hk hB hx e, (mem_filter.mp hx).2, (mem_filter.mp hy).2,
        hb,ite_eq_right e]
      decide
    rw [sum_congr rfl pt,sum_add_distrib,sum_ite_eq',ite_eq_left hx,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl line,sum_const,nsmul_eq_mul]

private theorem cross (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card = 29) {T : Finset (Fin v)} (ht : T ⊆ middle B) :
    ∑ x ∈ low B, ∑ y ∈ T, dot B x y * dot B x y = ((low B).card : ℤ) * T.card := by
  have pt (x : Fin v) (hx : x ∈ low B) (y : Fin v) (hy : y ∈ T) : dot B x y * dot B x y = 1 := by
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp (ht hy)).2
    have e : y ≠ x := by rintro rfl; omega
    rw [dot_eq,tight hv hk hB hx e,h1,h2,hb]
    decide
  have line (x : Fin v) (hx : x ∈ low B) :
      ∑ y ∈ T, dot B x y * dot B x y = (T.card:ℤ) := by
    rw [sum_congr rfl (pt x hx),sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl line,sum_const,nsmul_eq_mul]

-- A degree-15 column has at most k+7 units of pair excess to distribute.
private def excess (B : Finset (Finset (Fin v))) (x y : Fin v) := mult B {y,x} - 7

private theorem budget (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (x : Fin v) (hx : x ∈ middle B) (T : Finset (Fin v)) :
    ∑ y ∈ T, excess B x y ≤ k + 7 := by
  have dx := (mem_filter.mp hx).2
  let S := univ \ ({x} : Finset (Fin v))
  have eq (y : Fin v) (hy : y ∈ S) : excess B x y + 7 = mult B {y,x} := by
    exact Nat.sub_add_cancel (pairs hv hk hB _ (card_pair_eq_two_iff.mpr (by simpa [S] using hy)))
  have a := sum_congr (s₁ := S) rfl eq
  unfold S at a
  rw [sum_add_distrib,extendCount hB,dx,card_singleton,sum_const,smul_eq_mul,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_singleton] at a
  have c := sum_le_sum_of_subset_of_nonneg (f := excess B x) (subset_univ T)
    (fun _ _ _ => Nat.zero_le _)
  have d := sum_sdiff (f := excess B x) (subset_univ ({x} : Finset (Fin v)))
  rw [sum_singleton,show excess B x x = 8 by simp [excess,dx]] at d
  omega

private def penalty (n : ℕ) : ℤ := (↑(n%8) : ℤ) * (8 - ↑(n%8))

private theorem aggregate {α : Type} (T : Finset α) (g : α → ℕ) :
    penalty (∑ y ∈ T, g y) ≤ ∑ y ∈ T, penalty (g y) := by
  classical
  have step (a b : ℕ) : penalty (a+b) ≤ penalty a + penalty b := by
    have e : ∀ i j : Fin 8, penalty (i.val+j.val) ≤ penalty i.val + penalty j.val := by
      decide +kernel
    have q := e ⟨a%8,by omega⟩ ⟨b%8,by omega⟩
    unfold penalty at *
    rw [Nat.add_mod]
    simpa only [Nat.mod_mod] using q
  induction T using Finset.induction_on with
  | empty => simp; decide
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (step _ _).trans (Int.add_le_add_left ih _)

private theorem perRow (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card = 29) {T : Finset (Fin v)} (ht : T ⊆ middle B)
    (x : Fin v) (hx : x ∈ T) :
    ∑ y ∈ T, dot B x y * dot B x y ≤
      104*((k:ℤ)+7) + 9*T.card - (if k = 35 then 192 else 0) := by
  have dx := (mem_filter.mp (ht hx)).2
  have e (y : Fin v) (hy : y ∈ T) :
      dot B x y * dot B x y = 104*(excess B x y : ℤ) + 9 - 16*penalty (excess B x y) := by
    have lo : 7 ≤ mult B {y,x} := by
      by_cases h : y = x
      · simp [h,dx]
      exact pairs hv hk hB _ (card_pair_eq_two_iff.mpr h)
    have up : mult B {y,x} ≤ mult B {x} := card_le_card (fun a ha => by
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha,(insert_subset_iff.mp h).2⟩)
    have test : ∀ i : Fin 9, (4*(i.val:ℤ)-3)*(4*i.val-3) =
        104*i.val+9-16*penalty i.val := by decide +kernel
    have f : dot B x y = 4*(excess B x y : ℤ)-3 := by
      rw [dot_eq,dx,(mem_filter.mp (ht hy)).2,hb]
      unfold excess; omega
    rw [f]
    exact test ⟨_,show excess B x y < 9 by unfold excess; omega⟩
  rw [sum_congr rfl e,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← Nat.cast_sum,sum_const,nsmul_eq_mul]
  have p := aggregate T (excess B x)
  have b := budget hv hk hB x (ht hx) T
  generalize (∑ y ∈ T, excess B x y) = n at *
  have nn : 0 ≤ penalty n := Int.mul_nonneg (by omega) (by omega)
  split
  · by_cases h : n = 42
    · rw [h, show penalty 42 = 12 by decide] at p
      omega
    by_cases j : n = 41
    · rw [j, show penalty 41 = 7 by decide] at p
      omega
    omega
  omega

private def mat (S T a b : Finset (Fin v)) := 11 + 11 * frame S a b + 2 * frame T a b

-- Dropping the off-diagonal squares gives the lower bound for the squared norm.
private theorem diagonal (hb : B.card = 29) (S T : Finset (Fin v)) :
    let d := 11 + 11*(S.card:ℤ) + 2*T.card
    29*d*d ≤ ∑ a ∈ B, ∑ b ∈ B, mat S T a b * mat S T a b := by
  intro d
  have line (a : Finset (Fin v)) (ha : a ∈ B) :
      d*d ≤ ∑ b ∈ B, mat S T a b * mat S T a b := by
    have p (b : Finset (Fin v)) (_ : b ∈ B) :
        (if b = a then d*d else 0) ≤ mat S T a b * mat S T a b := by
      split
      · subst b; simp [mat,d,frame,sdiag]
      by_cases h : 0 ≤ mat S T a b
      · exact Int.mul_nonneg h h
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    simpa [ha] using sum_le_sum p
  have a := sum_le_sum line
  rw [sum_const,nsmul_eq_mul,hb,← mul_assoc] at a
  exact a

private theorem numeric (s : ℤ) (k : ℕ) (h : 20 ≤ s) (hs : s ≤ 27)
    (hk : 35 ≤ k) (hu : (k:ℤ) ≤ s+15) :
    let t := 89-2*s
    let d := 11+11*s+2*t
    ¬ 29*d*d ≤ 121*29*29 + 242*s + 44*t + 121*(s*(840+s)) +
      44*(s*t) + 4*(t*(104*(↑k+7) + 9*t - (if k = 35 then 192 else 0))) := by
  intro t d
  have step : t*(104*((k:ℤ)+7) + 9*t - (if k = 35 then 192 else 0)) ≤
      t*(104*(s+22) + 9*t - (if s = 20 then 192 else 0)) := by
    apply Int.mul_le_mul_of_nonneg_left _ (by unfold t; omega)
    split <;> split <;> omega
  have num : ∀ i : Fin 8,
      let a : ℤ := 20+i.val
      let b := 89-2*a
      let c := 11+11*a+2*b
      ¬ 29*c*c ≤ 121*29*29 + 242*a + 44*b + 121*(a*(840+a)) +
        44*(a*b) + 4*(b*(104*(a+22) + 9*b - (if a = 20 then 192 else 0))) := by
    decide +kernel
  have q := num ⟨(s-20).toNat,by omega⟩
  dsimp only at q
  rw [show (20:ℤ) + ↑(s-20).toNat = s by omega] at q
  unfold d t at *
  omega

private theorem impossible (hv : v+1 = 2*k) (hk : 35 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card = 29) : False := by
  have hk' : 10 ≤ k := by omega
  have upper := low_cap hv hk' hB (Or.inr hb)
  have lower := many hv hk' hB
  have pop := census hv hk' hB
  rw [hb] at lower pop
  obtain ⟨T,_,ht,nt⟩ := exists_subsuperset_card_eq (empty_subset (middle B))
    (show (∅ : Finset (Fin v)).card ≤ 89-2*(low B).card by simp) (by omega)
  have size : (T.card:ℤ) = 89-2*(low B).card := by omega
  have h1 := moment B (low B) 14 (fun _ hx => (mem_filter.mp hx).2) (by rw [hb]; decide)
  have h2 := moment B T 15 (fun _ hx => (mem_filter.mp (ht hx)).2) (by rw [hb]; decide)
  have h3 := lowSq hv hk' hB hb
  have h4 := cross hv hk' hB hb ht
  have h5 := sum_le_sum (perRow hv hk' hB hb ht)
  rw [sum_const,nsmul_eq_mul] at h5
  have e (a b : Finset (Fin v)) :
      mat (low B) T a b * mat (low B) T a b =
      121 + 242 * frame (low B) a b + 44 * frame T a b +
      121 * (frame (low B) a b * frame (low B) a b) +
      44 * (frame (low B) a b * frame T a b) + 4 * (frame T a b * frame T a b) := by
    unfold mat; grind
  have q := diagonal hb (low B) T
  dsimp only at q
  simp only [e,sum_add_distrib,← mul_sum,swap,h1,h2,h3,h4] at q
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hb] at q
  have num := numeric (↑(low B).card) k (by omega) (by omega) hk (by omega)
  rw [size] at q h5
  dsimp only at num
  omega

/-- The finite step uses both low and middle points. Beyond it reuse the original tail. -/
theorem lower35 (k : ℕ) (hk : 35 ≤ k) : LowerBound (2*k-1) k 4 30 := by
  by_cases ht : 43 ≤ k
  · exact bound30 k ht
  intro B hB
  have a := bound29 k (by omega) B hB
  by_contra h
  exact impossible (by omega) hk hB (by omega)

theorem exact35 (k : ℕ) (hk : 35 ≤ k)
    (hr : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 5 ∨ k % 8 = 7) :
    LowerBound (2*k-1) k 4 30 ∧ UpperBound (2*k-1) k 4 30 := by
  by_cases ht : 43 ≤ k
  · exact QuadBridge.exactTail k ht hr
  refine ⟨lower35 k hk, ?_⟩
  have h : k = 37 ∨ k = 39 ∨ k = 40 ∨ k = 41 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact QuadPlanes.series9 3
  · exact QuadPlanes.series13 3
  · exact QuadPlanes.series15 3
  · exact QuadPlanes.series1 4

theorem lower_73_37_4 : LowerBound 73 37 4 30 := lower35 37 (by decide)
theorem exact_73_37_4 : LowerBound 73 37 4 30 ∧ UpperBound 73 37 4 30 :=
  ⟨lower_73_37_4, QuadPlanes.upper_73_37_4⟩

end LeapsInBounds.Proofs.QuadFrame
