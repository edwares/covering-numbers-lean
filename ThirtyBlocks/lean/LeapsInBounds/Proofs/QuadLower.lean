module
public import LeapsInBounds.Statements.CoveringDesign
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs

/-! Short incidence proofs in the Leaps in Bounds statement types. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadLower
open Finset LeapsInBounds.CoveringDesign

variable {v k : ℕ} {B : Finset (Finset (Fin v))}

def mult (B : Finset (Finset (Fin v))) (S : Finset (Fin v)) :=
  (B.filter (S ⊆ ·)).card

def low (B : Finset (Finset (Fin v))) :=
  univ.filter (fun x => mult B {x} = 14)

theorem extendCount (hB : IsCovering v k 4 B) (S : Finset (Fin v)) :
    ∑ x ∈ univ \ S, mult B (insert x S) = mult B S * (k - S.card) := by
  have eq (x : Fin v) : B.filter (insert x S ⊆ ·) = (B.filter (S ⊆ ·)).filter (x ∈ ·) := by
    ext b
    simp only [mem_filter, insert_subset_iff]
    exact ⟨fun ⟨h,g,q⟩ => ⟨⟨h,q⟩,g⟩, fun ⟨⟨h,q⟩,g⟩ => ⟨h,g,q⟩⟩
  unfold mult
  simp only [eq, card_filter (fun (b : Finset (Fin v)) => _ ∈ b)]
  rw [sum_comm]
  apply sum_const_nat
  intro b hb
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  rw [← card_filter]
  have e : ((univ \ S).filter (· ∈ b)) = b \ S := by ext; simp [and_comm]
  rw [e,card_sdiff_of_subset hs, hB.1 b hb]

theorem extension (hB : IsCovering v k 4 B) (S : Finset (Fin v)) {m : ℕ}
    (h : ∀ T, T.card = S.card + 1 → m ≤ mult B T) :
    (v - S.card)*m ≤ mult B S * (k - S.card) := by
  have xle (x : Fin v) (hx : x ∈ univ \ S) : m ≤ mult B (insert x S) :=
    h _ (card_insert_of_notMem (mem_sdiff.mp hx).2)
  have a := sum_le_sum xle
  rw [extendCount hB, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ S),
    card_univ, Fintype.card_fin] at a
  exact a

theorem triples (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (S : Finset (Fin v)) (hS : S.card = 3) : 3 ≤ mult B S := by
  have a := extension hB S (m:=1) (fun T hT => by
    obtain ⟨b,hb,hs⟩ := hB.2 T (by omega)
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hs⟩⟩)
  by_contra h
  have := Nat.mul_le_mul_right (k - S.card) (show mult B S ≤ 2 by omega)
  omega

theorem pairs (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (S : Finset (Fin v)) (hS : S.card = 2) : 7 ≤ mult B S := by
  have a := extension hB S (m:=3) (fun T hT => triples hv hk hB _ (by omega))
  by_contra h
  have := Nat.mul_le_mul_right (k - S.card) (show mult B S ≤ 6 by omega)
  omega

theorem deg (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (x : Fin v) : 14 ≤ mult B {x} := by
  have a := extension hB {x} (m:=7) (fun T hT => pairs hv hk hB _ (by simpa using hT))
  rw [card_singleton] at a
  by_contra h
  have := Nat.mul_le_mul_right (k-1) (show mult B {x} ≤ 13 by omega)
  omega

theorem tight (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    {x y : Fin v} (hx : x ∈ low B) (hne : y ≠ x) : mult B {y,x} = 7 := by
  have ge (z : Fin v) (hz : z ∈ univ \ ({x} : Finset (Fin v))) : 7 ≤ mult B {z,x} :=
    pairs hv hk hB _ (card_pair_eq_two_iff.mpr (by simpa using hz))
  have hy : y ∈ univ \ ({x} : Finset (Fin v)) := by simp [hne]
  by_contra h
  have a := sum_lt_sum ge ⟨y,hy,lt_of_le_of_ne (ge y hy) (Ne.symm h)⟩
  rw [extendCount hB, (mem_filter.mp hx).2, sum_const, smul_eq_mul,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton] at a
  omega

theorem many (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B) :
    v * 15 ≤ B.card*k + (low B).card := by
  have a := extendCount hB ∅
  simp only [sdiff_empty, insert_empty_eq, card_empty, Nat.sub_zero] at a
  have e : mult B ∅ = B.card := by simp [mult]
  rw [e] at a
  have h (x : Fin v) (_ : x ∈ univ) : 15 ≤ mult B {x} + (if mult B {x} = 14 then 1 else 0) := by
    have := deg hv hk hB x
    split <;> omega
  have q := sum_le_sum h
  rw [sum_add_distrib, a, ← card_filter, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at q
  exact q

theorem bound28 (k : ℕ) (hk : 15 ≤ k) : LowerBound (2*k-1) k 4 28 := by
  intro B hB
  have hv : 2*k-1+1 = 2*k := by omega
  have a := many hv (by omega) hB
  have l := card_le_univ (low B)
  rw [Fintype.card_fin] at l
  by_contra h
  have := Nat.mul_le_mul_right k (show B.card ≤ 27 by omega)
  omega

private def sg (a : Finset (Fin v)) (x : Fin v) : ℤ := if x ∈ a then 1 else -1

private theorem ones (S : Finset (Fin v)) :
    (∑ b ∈ B, if S ⊆ b then (1:ℤ) else 0) = (mult B S : ℤ) := sum_boole _ _

private theorem col {x : Fin v} (hx : x ∈ low B) :
    ∑ b ∈ B, sg b x = 28 - (B.card : ℤ) := by
  have e (b : Finset (Fin v)) :
      sg b x = 2 * (if ({x} : Finset _) ⊆ b then (1:ℤ) else 0) - 1 := by
    by_cases h : x ∈ b <;> simp [sg,h]
  simp only [e, sum_sub_distrib, ← mul_sum, ones, (mem_filter.mp hx).2, sum_const, nsmul_eq_mul]
  omega

private theorem gram (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    {x y : Fin v} (hx : x ∈ low B) (hy : y ∈ low B) :
    ∑ b ∈ B, sg b x * sg b y = (if x = y then (28:ℤ) else 0) + (B.card - 28 : ℤ) := by
  by_cases h : x = y
  · subst y
    have e (b : Finset (Fin v)) : sg b x * sg b x = 1 := by unfold sg; split <;> decide
    simp only [e, sum_const, nsmul_eq_mul, ite_true]
    omega
  · have e (b : Finset (Fin v)) :
        sg b x * sg b y = 4*(if ({x,y} : Finset _) ⊆ b then (1:ℤ) else 0) -
        2*(if ({x} : Finset _) ⊆ b then (1:ℤ) else 0) -
        2*(if ({y} : Finset _) ⊆ b then (1:ℤ) else 0) + 1 := by
      by_cases a : x ∈ b <;> by_cases c : y ∈ b <;>
        simp [sg,insert_subset_iff,a,c]
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ones,
      (mem_filter.mp hx).2, (mem_filter.mp hy).2, tight hv hk hB hy h, sum_const,
      nsmul_eq_mul, ite_eq_right h]
    omega

private def lin (S : Finset (Fin v)) (w : Fin v → ℤ) (b : Finset (Fin v)) :=
  ∑ x ∈ S, w x * sg b x

private theorem moments (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    {S : Finset (Fin v)} (hs : S ⊆ low B) (hn : S.card = 28)
    (w : Fin v → ℤ) (hw : ∀ x, w x * w x = 1) :
    (∑ b ∈ B, lin S w b) = (∑ x ∈ S, w x) * (28 - (B.card:ℤ)) ∧
    (∑ b ∈ B, lin S w b * lin S w b) =
      784 + (↑B.card - 28) * ((∑ x ∈ S, w x)*(∑ x ∈ S, w x)) := by
  have off (x : Fin v) (hx : x ∈ S) :
      ∑ b ∈ B, sg b x * lin S w b = w x * 28 + (↑B.card - 28) * (∑ y ∈ S, w y) := by
    have e (b : Finset (Fin v)) (y : Fin v) :
        sg b x * (w y * sg b y) = w y * (sg b x * sg b y) := mul_left_comm _ _ _
    unfold lin
    simp only [mul_sum, e]
    rw [sum_comm]
    have each (y : Fin v) (hy : y ∈ S) :
        ∑ b ∈ B, w y * (sg b x * sg b y) =
          (if x=y then w y * 28 else 0) + (↑B.card - 28) * w y := by
      rw [← mul_sum, gram hv hk hB (hs hx) (hs hy), mul_add, mul_comm (w y) (↑B.card - 28)]
      split <;> simp
    rw [sum_congr rfl each, sum_add_distrib, sum_ite_eq, ite_eq_left hx]
  constructor
  · unfold lin
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [← mul_sum, col (hs hx)]
  · have e (b : Finset (Fin v)) : lin S w b * lin S w b =
        ∑ x ∈ S, w x * (sg b x * lin S w b) := by
      simp only [← mul_assoc, ← sum_mul]
      rfl
    have each (x : Fin v) (hx : x ∈ S) :
        ∑ b ∈ B, w x * (sg b x * lin S w b) =
          28 + (↑B.card-28) * (w x*(∑ y ∈ S, w y)) := by
      rw [← mul_sum, off x hx, mul_add, ← mul_assoc, hw, one_mul, mul_left_comm]
    simp only [e]
    rw [sum_comm, sum_congr rfl each, sum_add_distrib, sum_const, hn, nsmul_eq_mul,
        ← mul_sum, ← sum_mul]
    rfl

private theorem cmp {α : Type} {s : Finset α} {f g : α → ℤ}
    (hle : ∀ a ∈ s, f a ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact Int.add_le_add (hle a (mem_insert_self _ _)) (ih (fun i hi => hle i (mem_insert_of_mem hi)))

private theorem gap (u : ℤ) (h : 56 ≤ u*u-2*u) : 57 ≤ u*u-2*u := by
  by_cases a : u ≤ -7
  · have t := Int.mul_nonneg_of_nonpos_of_nonpos (a := u+7) (b := u-9) (by omega) (by omega)
    simp only [Int.add_mul, Int.mul_sub, Int.mul_comm u (9:ℤ)] at t
    omega
  by_cases b : 9 ≤ u
  · have t := Int.mul_nonneg (a := u+7) (b := u-9) (by omega) (by omega)
    simp only [Int.add_mul, Int.mul_sub, Int.mul_comm u (9:ℤ)] at t
    omega
  have t := Int.mul_nonpos_of_nonneg_of_nonpos (a := u+6) (b := u-8) (by omega) (by omega)
  simp only [Int.add_mul, Int.mul_sub, Int.mul_comm u (8:ℤ)] at t
  omega

private theorem evenRow (a b : Finset (Fin v)) (S : Finset (Fin v)) (hn : S.card = 28) :
    0 ≤ lin S (sg a) b * lin S (sg a) b + 2 * lin S (sg a) b := by
  have e (x : Fin v) : sg a x * sg b x =
      2 * (if sg a x = sg b x then (1:ℤ) else 0) - 1 := by
    unfold sg
    split <;> split <;> decide
  have l : lin S (sg a) b = 2*↑(S.filter (fun x => sg a x = sg b x)).card - 28 := by
    unfold lin
    simp only [e,sum_sub_distrib,← mul_sum, sum_boole, sum_const, hn, nsmul_eq_mul]
    rfl
  generalize lin S (sg a) b = t at *
  rw [Int.mul_comm 2, ← Int.mul_add]
  by_cases c : 0 ≤ t
  · exact Int.mul_nonneg c (by omega)
  exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem barrier (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    {S : Finset (Fin v)} (hs : S ⊆ low B) (hn : S.card = 28)
    (a : Finset (Fin v)) (ha : a ∈ B) :
    840 ≤ 784 + (↑B.card - 28 : ℤ) * ((∑ x ∈ S, sg a x)*(∑ x ∈ S, sg a x)) +
      2*((∑ x ∈ S, sg a x)*(28-↑B.card)) := by
  have hw (x : Fin v) : sg a x * sg a x = 1 := by unfold sg; split <;> decide
  have diag : lin S (sg a) a = 28 := by
    unfold lin
    simp only [hw, sum_const, nsmul_eq_mul, hn]
    rfl
  have q (b : Finset (Fin v)) (_ : b ∈ B) :
      (if b=a then (840:ℤ) else 0) ≤ lin S (sg a) b * lin S (sg a) b + 2 * lin S (sg a) b := by
    split
    · subst b; rw [diag]; decide
    exact evenRow _ _ _ hn
  have le := cmp q
  obtain ⟨first,second⟩ := moments hv hk hB hs hn (sg a) hw
  rw [sum_ite_eq', ite_eq_left ha, sum_add_distrib, ← mul_sum, first, second] at le
  exact le

/-- A 28- or 29-block example has at most 27 points of degree 14. -/
theorem low_cap (hv : v+1 = 2*k) (hk : 10 ≤ k) (hB : IsCovering v k 4 B)
    (hb : B.card = 28 ∨ B.card = 29) : (low B).card ≤ 27 := by
  by_contra h
  obtain ⟨S,_,hs,hn⟩ := exists_subsuperset_card_eq (empty_subset (low B))
    (by simp : (∅ : Finset (Fin v)).card ≤ 28) (by omega)
  rcases hb with hb|hb
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
    have t := barrier hv hk hB hs hn a ha
    rw [hb] at t
    simp at t
  · let w : Fin v → ℤ := fun _ => 1
    have hw (x : Fin v) : w x * w x = 1 := by rfl
    have step (a : Finset (Fin v)) (ha : a ∈ B) :
        (57:ℤ) ≤ lin S w a * lin S w a - 2 * lin S w a := by
      have t := barrier hv hk hB hs hn a ha
      rw [hb] at t
      apply gap
      simp only [lin,w,one_mul]
      simp at t
      omega
    have ll := cmp step
    obtain ⟨first,second⟩ := moments hv hk hB hs hn w hw
    rw [sum_sub_distrib, ← mul_sum, first, second, sum_const, hb] at ll
    simp only [w, sum_const, hn, nsmul_eq_mul] at ll
    exact (by decide : ¬ ((29:ℤ)*57 ≤ 784+(29-28)*((28*1)*(28*1))-2*((28*1)*(28-29)))) ll

theorem bound29 (k : ℕ) (hk : 22 ≤ k) : LowerBound (2*k-1) k 4 29 := by
  intro B hB
  have a := bound28 k (by omega) B hB
  by_contra h
  have hb : B.card = 28 := by omega
  have hv : 2*k-1+1 = 2*k := by omega
  have b := many hv (by omega) hB
  have c := low_cap hv (by omega) hB (Or.inl hb)
  rw [hb] at b
  omega

theorem bound30 (k : ℕ) (hk : 43 ≤ k) : LowerBound (2*k-1) k 4 30 := by
  intro B hB
  have a := bound29 k (by omega) B hB
  by_contra h
  have hb : B.card = 29 := by omega
  have hv : 2*k-1+1 = 2*k := by omega
  have b := many hv (by omega) hB
  have c := low_cap hv (by omega) hB (Or.inr hb)
  rw [hb] at b
  omega

theorem lower_29_15_4 : LowerBound 29 15 4 28 := bound28 15 (by decide)
theorem lower_43_22_4 : LowerBound 43 22 4 29 := bound29 22 (by decide)
theorem lower_85_43_4 : LowerBound 85 43 4 30 := bound30 43 (by decide)
theorem lower_89_45_4 : LowerBound 89 45 4 30 := bound30 45 (by decide)
theorem lower_93_47_4 : LowerBound 93 47 4 30 := bound30 47 (by decide)
theorem lower_95_48_4 : LowerBound 95 48 4 30 := bound30 48 (by decide)
theorem lower_97_49_4 : LowerBound 97 49 4 30 := bound30 49 (by decide)
/-- Exact interface for a future proof of the unresolved small interval. -/
theorem fromSmall (k : ℕ) (hk : 16 ≤ k)
    (small : ∀ j : ℕ, 16 ≤ j → j ≤ 42 →
      ∀ B : Finset (Finset (Fin (2*j-1))), IsCovering (2*j-1) j 4 B →
        B.card ≤ 29 → j - 15 ≤ (low B).card → False) :
    LowerBound (2*k-1) k 4 30 := by
  by_cases h : 43 ≤ k
  · exact bound30 k h
  intro B hB
  by_contra he
  have hv : 2*k-1+1 = 2*k := by omega
  have a := many hv (by omega) hB
  have hb : B.card ≤ 29 := by omega
  have b := Nat.mul_le_mul_right k hb
  exact small k hk (by omega) B hB hb (by omega)

end LeapsInBounds.Proofs.QuadLower
