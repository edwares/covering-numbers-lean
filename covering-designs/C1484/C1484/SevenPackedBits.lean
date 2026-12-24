module

public import C1484.SevenPackedProof

/-! Rows, four-sets and bit intervals in the packed calculation. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

theorem tile_at {n m a x y : ℕ} (f : ℕ → ℕ) (hx : x < m) (hy : y < n) :
    (tile n f m a).testBit (n*x+y) = (f (a+x)).testBit y := by
  induction m generalizing x a with
  | zero => omega
  | succ m ih =>
    rw [tile, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, ones,
      Nat.testBit_two_pow_sub_one]
    cases x with
    | zero => simp [hy, Nat.not_le.mpr hy]
    | succ x =>
      have lt : n ≤ n * x.succ + y := by rw [Nat.mul_succ]; omega
      have ee : n * x.succ + y - n = n * x + y := by rw [Nat.mul_succ]; omega
      have aa : a + 1 + x = a + x.succ := by omega
      simp only [decide_eq_false (Nat.not_lt.mpr lt), Bool.and_false, Bool.false_or,
        decide_eq_true lt, Bool.true_and, ee, ih (Nat.lt_of_succ_lt_succ hx), aa]

theorem or_at {l : List ℕ} {b : ℕ} :
    (l.foldr (· ||| ·) 0).testBit b = true ↔ ∃ x ∈ l, x.testBit b = true := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Nat.testBit_or, ih]

theorem and_at {l : List ℕ} {b init : ℕ} :
    (l.foldr (· &&& ·) init).testBit b = true ↔
    (∀ x ∈ l, x.testBit b = true) ∧ init.testBit b = true := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Nat.testBit_and, ih, and_assoc]

theorem support_at {n : ℕ} (A : Point → Finset (Fin n)) (i : Point) (r : Fin n)
    (h : r ∈ A i) : (support A i).testBit r.val = true := by
  apply or_at.mpr
  refine ⟨_, List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩, ?_⟩
  simp [h]

theorem four_at {i j k z : Point} {C : Codes} {y : ℕ}
    (h : hits (read C y) {i,j,k,z}) : (four C i j k z).testBit y = true := by
  obtain ⟨r,sub⟩ := h
  simp only [insert_subset_iff,singleton_subset_iff,in_traceRow,read,mem_filter] at sub
  let f (r : Fin 7) := C i r &&& C j r &&& C k r &&& C z r
  have atR : (f r).testBit y = true := by
    simp [f,Nat.testBit_and,sub.1.2,sub.2.1.2,sub.2.2.1.2,sub.2.2.2.2]
  have any : ∀ a : Fin 7, (f a).testBit y = true →
      (four C i j k z).testBit y = true := by
    simp only [four, Nat.testBit_or, Bool.or_eq_true, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨fun h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))),
      fun h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
      fun h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
      fun h => Or.inl (Or.inl (Or.inl (Or.inr h))),
      fun h => Or.inl (Or.inl (Or.inr h)),
      fun h => Or.inl (Or.inr h),
      fun h => Or.inr h,
      trivial⟩
  exact any r atR

structure Lane (A : Array6) (X Y : Side) (T : Test) (b : ℕ) : Prop where
  common : T.core = support A
  x : read T.left b = X
  y : read T.right b = Y
  active : T.full.testBit b = true

theorem lane {B : Data} {m a x y : ℕ} (A : Array6)
    (hx : x < m) (hy : y < B.n) :
    Lane A (read B.L (a+x)) (read B.D y) (prep A B a m) (B.n*x+y) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · funext i
    ext r
    simp only [read,mem_filter,mem_univ,true_and,prep,tile_at _ hx hy]
    split <;> simp_all [ones,Nat.testBit_two_pow_sub_one]
  · funext i
    ext r
    simp only [read,mem_filter,mem_univ,true_and,prep,tile_at _ hx hy]
  · change (2 ^ (B.n*m) - 1).testBit (B.n*x+y) = true
    rw [Nat.testBit_two_pow_sub_one]
    apply decide_eq_true
    have := Nat.mul_le_mul_left B.n hx
    rw [Nat.mul_succ] at this
    omega

variable {A : Array6} {X Y : Side} {T : Test} {b : ℕ}

theorem no_quad (h : Lane A X Y T b) (i j k z : Point)
    (on : (quad T i j k z).testBit b = true) :
    ¬ hits A {i,j,k,z} ∧ ¬ hits X {i,j,k,z} ∧ ¬ hits Y {i,j,k,z} := by
  unfold quad at on
  split at on
  · simp at on
  next hz =>
    have eq : T.core i &&& T.core j &&& T.core k &&& T.core z = 0 := by simpa using hz
    rw [Nat.testBit_xor, h.active, Nat.testBit_or] at on
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r,sub⟩
      simp only [insert_subset_iff,singleton_subset_iff,in_traceRow] at sub
      have := congrArg (fun w : ℕ => w.testBit r.val) eq
      simp [h.common, Nat.testBit_and, support_at A i r sub.1, support_at A j r sub.2.1,
        support_at A k r sub.2.2.1, support_at A z r sub.2.2.2] at this
    · rw [← h.x]
      intro hit
      simp [four_at hit] at on
    · rw [← h.y]
      intro hit
      simp [four_at hit] at on

end C1484.Seven.Packed
