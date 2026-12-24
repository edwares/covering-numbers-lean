module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card

/-!
# Iterated residual capacity on a finite ground set

A demand is a lower bound on the number of indexed rows containing a
given subset. Each step counts one-point extensions of that subset.
-/

@[expose] public section
open Finset
namespace ResidualCapacity

variable {V I : Type*} [DecidableEq V]

/-- Natural ceiling of a quotient. A zero capacity returns the trivial lower
bound zero. An infeasible positive demand at zero capacity can be detected
directly by `total_le_slots`. -/
def rounded (a c : ℕ) : ℕ := (a + (c - 1)) / c

theorem rounded_le {a c n : ℕ} (h : a ≤ n * c) : rounded a c ≤ n := by
  by_cases z : c = 0
  · simp [rounded,z]
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero z)).mpr
  rw [Nat.succ_mul]
  omega

/-- Repeated rows with distinct indices count separately. -/
def through [Fintype I] (R : I → Finset V) (S : Finset V) : Finset I :=
  univ.filter fun u => S ⊆ R u

/-- The family of obligations may consist of sets of different sizes. -/
def Covers (R : I → Finset V) (U : Finset (Finset V)) : Prop :=
  ∀ q ∈ U, ∃ u, q ⊆ R u

def Supported [Fintype I] (R : I → Finset V) (d : Finset V → ℕ) : Prop :=
  ∀ S, d S ≤ (through R S).card

def Fits (R : I → Finset V) (c : Finset V → ℕ) : Prop :=
  ∀ S u, S ⊆ R u → (R u \ S).card ≤ c S

/-- If S lies in any obligation, require one row through S. -/
def shadow (U : Finset (Finset V)) (S : Finset V) : ℕ :=
  if ∃ q ∈ U, S ⊆ q then 1 else 0

theorem shadow_supported [Fintype I] {R : I → Finset V} {U : Finset (Finset V)}
    (cov : Covers R U) : Supported R (shadow U) := by
  intro S
  unfold shadow
  split
  next h =>
    obtain ⟨q,hq,s⟩ := h
    obtain ⟨u,hu⟩ := cov q hq
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,s.trans hu⟩⟩
  · exact Nat.zero_le _

/-- The number of additional available positions in a row of width at most k. -/
def slots (k : ℕ) (S : Finset V) := k - S.card

theorem slots_fit {R : I → Finset V} {k : ℕ} (width : ∀ u, (R u).card ≤ k) :
    Fits R (slots k) := by
  intro S u h
  rw [card_sdiff_of_subset h]
  exact Nat.sub_le_sub_right (width u) _

variable [Fintype V]

/-- Total lower demand on one-point extensions of S. -/
def total (d : Finset V → ℕ) (S : Finset V) : ℕ :=
  ∑ x ∈ univ \ S, d (insert x S)

/-- A single rounded counting step. -/
def lift (c d : Finset V → ℕ) (S : Finset V) : ℕ :=
  rounded (total d S) (c S)

/-- Any number of rounds is sound, starting from any supported demand. -/
def iterate (c d : Finset V → ℕ) : ℕ → Finset V → ℕ
  | 0 => d
  | n + 1 => lift c (iterate c d n)

variable [Fintype I] {R : I → Finset V} {d c : Finset V → ℕ}

theorem extension_identity (R : I → Finset V) (S : Finset V) :
    total (fun q => (through R q).card) S =
      ∑ u ∈ through R S, (R u \ S).card := by
  have step (x : V) : through R (insert x S) =
      (through R S).filter fun u => x ∈ R u := by
    ext u
    simp [through,insert_subset_iff,and_comm]
  unfold total
  simp_rw [step,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter]
  have e : (univ \ S).filter (fun x => x ∈ R u) = R u \ S := by
    ext x
    simp [and_comm]
  rw [e]

theorem total_le_slots (h : Supported R d) (S : Finset V) :
    total d S ≤ ∑ u ∈ through R S, (R u \ S).card := by
  rw [← extension_identity]
  exact sum_le_sum fun x _ => h _

theorem lift_supported (cap : Fits R c) (h : Supported R d) :
    Supported R (lift c d) := by
  intro S
  apply rounded_le
  apply (total_le_slots h S).trans
  calc
    _ ≤ ∑ _ ∈ through R S, c S :=
      sum_le_sum fun u hu => cap S u (mem_filter.mp hu).2
    _ = _ := by simp

theorem iterate_supported (cap : Fits R c) (h : Supported R d) (n : ℕ) :
    Supported R (iterate c d n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact lift_supported cap ih

/-- The capacity uses the actual row sizes and allows arbitrary repetitions. -/
theorem incidence_bound (h : Supported R d) :
    (∑ i : V, d {i}) ≤ ∑ u, (R u).card := by
  have count := total_le_slots h ∅
  simpa [total,through] using count

theorem iterated_bound (cap : Fits R c) (h : Supported R d) (n : ℕ) :
    (∑ i : V, iterate c d n {i}) ≤ ∑ u, (R u).card :=
  incidence_bound (iterate_supported cap h n)

theorem row_bound (cap : Fits R c) (h : Supported R d) (n : ℕ) :
    iterate c d n ∅ ≤ Fintype.card I := by
  simpa [through] using iterate_supported cap h n ∅

/-- A third mark is required if some obligation contains all three marks. -/
def third (U : Finset (Finset V)) (i j : V) :=
  (univ \ ({i,j} : Finset V)).filter fun z => ∃ q ∈ U, insert z {i,j} ⊆ q

/-- The explicit point and pair formula with diagonal omitted. -/
def demand (k : ℕ) (U : Finset (Finset V)) (i : V) :=
  rounded (∑ j ∈ univ.erase i, rounded (third U i j).card (k-2)) (k-1)

theorem demand_eq (k : ℕ) (U : Finset (Finset V)) (i : V) :
    demand k U i = iterate (slots k) (shadow U) 2 {i} := by
  simp only [demand,iterate,lift,total,slots,card_singleton,sdiff_singleton_eq_erase]
  congr 1
  apply sum_congr rfl
  intro j hj
  have ne := (mem_erase.mp hj).1
  rw [pair_comm j i,card_pair ne.symm]
  simp only [third,card_eq_sum_ones,sum_filter,shadow]

/-- Arbitrary finite marks, arbitrary many indexed rows of possibly unequal
sizes, and arbitrary covered obligations. Only the width upper bound is used. -/
theorem residual_bound {U : Finset (Finset V)} {k : ℕ}
    (width : ∀ u, (R u).card ≤ k) (cov : Covers R U) :
    (∑ i : V, demand k U i) ≤ ∑ u, (R u).card := by
  simp_rw [demand_eq]
  exact iterated_bound (slots_fit width) (shadow_supported cov) 2

theorem excluded {U : Finset (Finset V)} {k : ℕ}
    (width : ∀ u, (R u).card ≤ k)
    (large : Fintype.card I * k < ∑ i : V, demand k U i) : ¬ Covers R U := by
  intro cov
  have cap : (∑ u, (R u).card) ≤ Fintype.card I * k := by
    calc
      _ ≤ ∑ _ : I, k := sum_le_sum (fun u _ => width u)
      _ = _ := by simp
  exact (not_le.mpr large) ((residual_bound width cov).trans cap)

end ResidualCapacity
