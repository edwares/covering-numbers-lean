module

public import TripleCover.Basic

@[expose] public section

/-! All relevant omission inequalities reduce to a Boolean problem
on 18 indicators. A row must omit at least two types, a pair at least
three and the three together at least five. A set contains at least
s types iff it meets every subset of 7 − s of the six types.
The final clauses exclude triples with no visible or residual meeting. -/

namespace TripleCover.One
set_option maxHeartbeats 3000000

def total6 (a : Nat → Nat) : Nat :=
  a 206 + a 316 + a 481 + a 626 + a 665 + a 775

def present (a : Nat → Nat) (x : Nat) : Bool := decide (0 < a x)

def wide1 (a : Nat → Bool) : Prop :=
  (a 206 ∨ a 316 ∨ a 481 ∨ a 626 ∨ a 665) ∧
  (a 206 ∨ a 316 ∨ a 481 ∨ a 626 ∨ a 775) ∧
  (a 206 ∨ a 316 ∨ a 481 ∨ a 665 ∨ a 775) ∧
  (a 206 ∨ a 316 ∨ a 626 ∨ a 665 ∨ a 775) ∧
  (a 206 ∨ a 481 ∨ a 626 ∨ a 665 ∨ a 775) ∧
  (a 316 ∨ a 481 ∨ a 626 ∨ a 665 ∨ a 775)

theorem spread1 {g : Nat} (g2 : 2 ≤ g) (a : Nat → Nat)
    (ha : 3*g ≤ total6 a + 3)
    (bound : ∀ i, a i ≤ g) :
    wide1 (fun i => present a i) := by
  have b206 := bound 206
  have b316 := bound 316
  have b481 := bound 481
  have b626 := bound 626
  have b665 := bound 665
  have b775 := bound 775
  unfold total6 at ha
  simp only [wide1, present, decide_eq_true_eq]
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> omega

def wide2 (a : Nat → Bool) : Prop :=
  (a 206 ∨ a 316 ∨ a 481 ∨ a 626) ∧
  (a 206 ∨ a 316 ∨ a 481 ∨ a 665) ∧
  (a 206 ∨ a 316 ∨ a 481 ∨ a 775) ∧
  (a 206 ∨ a 316 ∨ a 626 ∨ a 665) ∧
  (a 206 ∨ a 316 ∨ a 626 ∨ a 775) ∧
  (a 206 ∨ a 316 ∨ a 665 ∨ a 775) ∧
  (a 206 ∨ a 481 ∨ a 626 ∨ a 665) ∧
  (a 206 ∨ a 481 ∨ a 626 ∨ a 775) ∧
  (a 206 ∨ a 481 ∨ a 665 ∨ a 775) ∧
  (a 206 ∨ a 626 ∨ a 665 ∨ a 775) ∧
  (a 316 ∨ a 481 ∨ a 626 ∨ a 665) ∧
  (a 316 ∨ a 481 ∨ a 626 ∨ a 775) ∧
  (a 316 ∨ a 481 ∨ a 665 ∨ a 775) ∧
  (a 316 ∨ a 626 ∨ a 665 ∨ a 775) ∧
  (a 481 ∨ a 626 ∨ a 665 ∨ a 775)

theorem spread2 {g : Nat} (g2 : 2 ≤ g) (a b : Nat → Nat)
    (ha : 3*g ≤ total6 a + 3)
    (hb : 3*g ≤ total6 b + 3)
    (bound : ∀ i, a i + b i ≤ g) :
    wide2 (fun i => present a i || present b i) := by
  have b206 := bound 206
  have b316 := bound 316
  have b481 := bound 481
  have b626 := bound 626
  have b665 := bound 665
  have b775 := bound 775
  unfold total6 at ha hb
  simp only [wide2, present, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> omega

def wide3 (a : Nat → Bool) : Prop :=
  (a 206 ∨ a 316) ∧
  (a 206 ∨ a 481) ∧
  (a 206 ∨ a 626) ∧
  (a 206 ∨ a 665) ∧
  (a 206 ∨ a 775) ∧
  (a 316 ∨ a 481) ∧
  (a 316 ∨ a 626) ∧
  (a 316 ∨ a 665) ∧
  (a 316 ∨ a 775) ∧
  (a 481 ∨ a 626) ∧
  (a 481 ∨ a 665) ∧
  (a 481 ∨ a 775) ∧
  (a 626 ∨ a 665) ∧
  (a 626 ∨ a 775) ∧
  (a 665 ∨ a 775)

theorem spread3 {g : Nat} (g2 : 2 ≤ g) (a b c : Nat → Nat)
    (ha : 3*g ≤ total6 a + 3)
    (hb : 3*g ≤ total6 b + 3)
    (hc : 3*g ≤ total6 c + 3)
    (bound : ∀ i, a i + b i + c i ≤ g) :
    wide3 (fun i => present a i || present b i || present c i) := by
  have b206 := bound 206
  have b316 := bound 316
  have b481 := bound 481
  have b626 := bound 626
  have b665 := bound 665
  have b775 := bound 775
  unfold total6 at ha hb hc
  simp only [wide3, present, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> omega

set_option linter.unusedVariables false in
set_option maxHeartbeats 5000000 in
theorem omission_contradiction (a b c : Nat → Bool)
    (ha : wide1 a) (hb : wide1 b) (hc : wide1 c)
    (hab : wide2 fun i => a i || b i)
    (hac : wide2 fun i => a i || c i)
    (hbc : wide2 fun i => b i || c i)
    (habc : wide3 fun i => a i || b i || c i)
    (avoid : ∀ i j k : Nat, i &&& j &&& k = 0 → i ≠ j → i ≠ k → j ≠ k →
      ¬ (a i ∧ b j ∧ c k)) : False := by
  unfold wide1 at ha hb hc
  unfold wide2 at hab hac hbc
  unfold wide3 at habc
  have u0 := avoid 206 316 481 (by decide) (by decide) (by decide) (by decide)
  have u1 := avoid 206 316 626 (by decide) (by decide) (by decide) (by decide)
  have u2 := avoid 206 481 316 (by decide) (by decide) (by decide) (by decide)
  have u3 := avoid 206 481 775 (by decide) (by decide) (by decide) (by decide)
  have u4 := avoid 206 626 316 (by decide) (by decide) (by decide) (by decide)
  have u5 := avoid 206 626 665 (by decide) (by decide) (by decide) (by decide)
  have u6 := avoid 206 665 626 (by decide) (by decide) (by decide) (by decide)
  have u7 := avoid 206 665 775 (by decide) (by decide) (by decide) (by decide)
  have u8 := avoid 206 775 481 (by decide) (by decide) (by decide) (by decide)
  have u9 := avoid 206 775 665 (by decide) (by decide) (by decide) (by decide)
  have u10 := avoid 316 206 481 (by decide) (by decide) (by decide) (by decide)
  have u11 := avoid 316 206 626 (by decide) (by decide) (by decide) (by decide)
  have u12 := avoid 316 481 206 (by decide) (by decide) (by decide) (by decide)
  have u13 := avoid 316 481 665 (by decide) (by decide) (by decide) (by decide)
  have u14 := avoid 316 626 206 (by decide) (by decide) (by decide) (by decide)
  have u15 := avoid 316 626 775 (by decide) (by decide) (by decide) (by decide)
  have u16 := avoid 316 665 481 (by decide) (by decide) (by decide) (by decide)
  have u17 := avoid 316 665 775 (by decide) (by decide) (by decide) (by decide)
  have u18 := avoid 316 775 626 (by decide) (by decide) (by decide) (by decide)
  have u19 := avoid 316 775 665 (by decide) (by decide) (by decide) (by decide)
  have u20 := avoid 481 206 316 (by decide) (by decide) (by decide) (by decide)
  have u21 := avoid 481 206 775 (by decide) (by decide) (by decide) (by decide)
  have u22 := avoid 481 316 206 (by decide) (by decide) (by decide) (by decide)
  have u23 := avoid 481 316 665 (by decide) (by decide) (by decide) (by decide)
  have u24 := avoid 481 626 665 (by decide) (by decide) (by decide) (by decide)
  have u25 := avoid 481 626 775 (by decide) (by decide) (by decide) (by decide)
  have u26 := avoid 481 665 316 (by decide) (by decide) (by decide) (by decide)
  have u27 := avoid 481 665 626 (by decide) (by decide) (by decide) (by decide)
  have u28 := avoid 481 775 206 (by decide) (by decide) (by decide) (by decide)
  have u29 := avoid 481 775 626 (by decide) (by decide) (by decide) (by decide)
  have u30 := avoid 626 206 316 (by decide) (by decide) (by decide) (by decide)
  have u31 := avoid 626 206 665 (by decide) (by decide) (by decide) (by decide)
  have u32 := avoid 626 316 206 (by decide) (by decide) (by decide) (by decide)
  have u33 := avoid 626 316 775 (by decide) (by decide) (by decide) (by decide)
  have u34 := avoid 626 481 665 (by decide) (by decide) (by decide) (by decide)
  have u35 := avoid 626 481 775 (by decide) (by decide) (by decide) (by decide)
  have u36 := avoid 626 665 206 (by decide) (by decide) (by decide) (by decide)
  have u37 := avoid 626 665 481 (by decide) (by decide) (by decide) (by decide)
  have u38 := avoid 626 775 316 (by decide) (by decide) (by decide) (by decide)
  have u39 := avoid 626 775 481 (by decide) (by decide) (by decide) (by decide)
  have u40 := avoid 665 206 626 (by decide) (by decide) (by decide) (by decide)
  have u41 := avoid 665 206 775 (by decide) (by decide) (by decide) (by decide)
  have u42 := avoid 665 316 481 (by decide) (by decide) (by decide) (by decide)
  have u43 := avoid 665 316 775 (by decide) (by decide) (by decide) (by decide)
  have u44 := avoid 665 481 316 (by decide) (by decide) (by decide) (by decide)
  have u45 := avoid 665 481 626 (by decide) (by decide) (by decide) (by decide)
  have u46 := avoid 665 626 206 (by decide) (by decide) (by decide) (by decide)
  have u47 := avoid 665 626 481 (by decide) (by decide) (by decide) (by decide)
  have u48 := avoid 665 775 206 (by decide) (by decide) (by decide) (by decide)
  have u49 := avoid 665 775 316 (by decide) (by decide) (by decide) (by decide)
  have u50 := avoid 775 206 481 (by decide) (by decide) (by decide) (by decide)
  have u51 := avoid 775 206 665 (by decide) (by decide) (by decide) (by decide)
  have u52 := avoid 775 316 626 (by decide) (by decide) (by decide) (by decide)
  have u53 := avoid 775 316 665 (by decide) (by decide) (by decide) (by decide)
  have u54 := avoid 775 481 206 (by decide) (by decide) (by decide) (by decide)
  have u55 := avoid 775 481 626 (by decide) (by decide) (by decide) (by decide)
  have u56 := avoid 775 626 316 (by decide) (by decide) (by decide) (by decide)
  have u57 := avoid 775 626 481 (by decide) (by decide) (by decide) (by decide)
  have u58 := avoid 775 665 206 (by decide) (by decide) (by decide) (by decide)
  have u59 := avoid 775 665 316 (by decide) (by decide) (by decide) (by decide)
  clear avoid
  simp only [Bool.or_eq_true, or_assoc] at hab hac hbc habc
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := ha
  obtain ⟨d6, d7, d8, d9, d10, d11⟩ := hb
  obtain ⟨d12, d13, d14, d15, d16, d17⟩ := hc
  obtain ⟨d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32⟩ := hab
  obtain ⟨d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47⟩ := hac
  obtain ⟨d48, d49, d50, d51, d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62⟩ := hbc
  obtain ⟨d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74, d75, d76, d77⟩ := habc
  by_cases t1 : a 206
  · by_cases t8 : b 316
    · have f15 : ¬ c 481 := fun z => u0 ⟨t1, t8, z⟩
      have f16 : ¬ c 626 := fun z => u1 ⟨t1, t8, z⟩
      by_cases t18 : c 775
      · have f9 : ¬ b 481 := fun z => u3 ⟨t1, z, t18⟩
        have f11 : ¬ b 665 := fun z => u7 ⟨t1, z, t18⟩
        have f4 : ¬ a 626 := fun z => u33 ⟨z, t8, t18⟩
        have f5 : ¬ a 665 := fun z => u43 ⟨z, t8, t18⟩
        by_cases t3 : a 481
        · have f7 : ¬ b 206 := fun z => u21 ⟨t3, z, t18⟩
          have f13 : ¬ c 206 := fun z => u22 ⟨t3, t8, z⟩
          have f17 : ¬ c 665 := fun z => u23 ⟨t3, t8, z⟩
          have t14 : c 316 := Or.resolve_right (Or.resolve_left d12 f13) (Or.elim · f15 (Or.elim · f16 f17))
          have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d54 f7) f13) f9) f15) (Or.elim · f16 (Or.elim · f11 f17))
          exact u4 ⟨t1, t10, t14⟩
        · have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d72 t3) f9) f15) f4) f16
          have t17 : c 665 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d73 t3) f9) f15) f5) f11)
          exact u5 ⟨t1, t10, t17⟩
      · by_cases t17 : c 665
        · have f10 : ¬ b 626 := fun z => u5 ⟨t1, z, t17⟩
          have f12 : ¬ b 775 := fun z => u9 ⟨t1, z, t17⟩
          have f3 : ¬ a 481 := fun z => u23 ⟨z, t8, t17⟩
          have f6 : ¬ a 775 := fun z => u53 ⟨z, t8, t17⟩
          have t9 : b 481 := Or.resolve_right (Or.resolve_left d74 f3) (Or.elim · f15 (Or.elim · f6 (Or.elim · f12 t18)))
          have t4 : a 626 := Or.resolve_right d76 (Or.elim · f10 (Or.elim · f16 (Or.elim · f6 (Or.elim · f12 t18))))
          exact u34 ⟨t4, t9, t17⟩
        · have t13 : c 206 := Or.resolve_right d16 (Or.elim · f15 (Or.elim · f16 (Or.elim · t17 t18)))
          have t14 : c 316 := Or.resolve_right d17 (Or.elim · f15 (Or.elim · f16 (Or.elim · t17 t18)))
          have f9 : ¬ b 481 := fun z => u2 ⟨t1, z, t14⟩
          have f10 : ¬ b 626 := fun z => u4 ⟨t1, z, t14⟩
          have f3 : ¬ a 481 := fun z => u22 ⟨z, t8, t13⟩
          have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d72 f3) f9) f15) (Or.elim · f10 f16)
          exact u32 ⟨t4, t8, t13⟩
    · by_cases t9 : b 481
      · have f14 : ¬ c 316 := fun z => u2 ⟨t1, t9, z⟩
        have f18 : ¬ c 775 := fun z => u3 ⟨t1, t9, z⟩
        by_cases t17 : c 665
        · have f10 : ¬ b 626 := fun z => u5 ⟨t1, z, t17⟩
          have f12 : ¬ b 775 := fun z => u9 ⟨t1, z, t17⟩
          have f2 : ¬ a 316 := fun z => u13 ⟨z, t9, t17⟩
          have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d71 f2) t8) f14) (Or.elim · f12 f18)
          have f4 : ¬ a 626 := fun z => u34 ⟨z, t9, t17⟩
          have t16 : c 626 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d69 f2) t8) f14) f4) f10)
          exact u55 ⟨t6, t9, t16⟩
        · by_cases t16 : c 626
          · have f11 : ¬ b 665 := fun z => u6 ⟨t1, z, t16⟩
            have f5 : ¬ a 665 := fun z => u45 ⟨z, t9, t16⟩
            have t2 : a 316 := Or.resolve_right d70 (Or.elim · t8 (Or.elim · f14 (Or.elim · f5 (Or.elim · f11 t17))))
            have f7 : ¬ b 206 := fun z => u11 ⟨t2, z, t16⟩
            have f13 : ¬ c 206 := fun z => u12 ⟨t2, t9, z⟩
            have t15 : c 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left d14 f13) f14) (Or.elim · t17 f18)
            have t12 : b 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d53 f7) f13) t8) f14) f11) t17) f18
            exact u8 ⟨t1, t12, t15⟩
          · have t13 : c 206 := Or.resolve_right d15 (Or.elim · f14 (Or.elim · t16 (Or.elim · t17 f18)))
            have t15 : c 481 := Or.resolve_right (Or.resolve_left d17 f14) (Or.elim · t16 (Or.elim · t17 f18))
            have f12 : ¬ b 775 := fun z => u8 ⟨t1, z, t15⟩
            have f2 : ¬ a 316 := fun z => u12 ⟨z, t9, t13⟩
            have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d71 f2) t8) f14) (Or.elim · f12 f18)
            exact u54 ⟨t6, t9, t13⟩
      · by_cases t10 : b 626
        · have f14 : ¬ c 316 := fun z => u4 ⟨t1, t10, z⟩
          have f17 : ¬ c 665 := fun z => u5 ⟨t1, t10, z⟩
          by_cases t18 : c 775
          · have f11 : ¬ b 665 := fun z => u7 ⟨t1, z, t18⟩
            have f2 : ¬ a 316 := fun z => u15 ⟨z, t10, t18⟩
            have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d70 f2) t8) f14) (Or.elim · f11 f17)
            have f3 : ¬ a 481 := fun z => u25 ⟨z, t10, t18⟩
            have t15 : c 481 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d68 f2) t8) f14) f3) t9)
            exact u47 ⟨t5, t10, t15⟩
          · by_cases t15 : c 481
            · have f12 : ¬ b 775 := fun z => u8 ⟨t1, z, t15⟩
              have f5 : ¬ a 665 := fun z => u47 ⟨z, t10, t15⟩
              have f6 : ¬ a 775 := fun z => u57 ⟨z, t10, t15⟩
              have t2 : a 316 := Or.resolve_right d71 (Or.elim · t8 (Or.elim · f14 (Or.elim · f6 (Or.elim · f12 t18))))
              have t11 : b 665 := Or.resolve_right (Or.resolve_left d77 f5) (Or.elim · f17 (Or.elim · f6 (Or.elim · f12 t18)))
              exact u16 ⟨t2, t11, t15⟩
            · have t13 : c 206 := Or.resolve_right d14 (Or.elim · f14 (Or.elim · t15 (Or.elim · f17 t18)))
              have t16 : c 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left d17 f14) t15) (Or.elim · f17 t18)
              have f11 : ¬ b 665 := fun z => u6 ⟨t1, z, t16⟩
              have t12 : b 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d60 t8) f14) t9) t15) f11) f17) t18
              have f2 : ¬ a 316 := fun z => u14 ⟨z, t10, t13⟩
              have t3 : a 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d68 f2) t8) f14) (Or.elim · t9 t15)
              exact u28 ⟨t3, t12, t13⟩
        · by_cases t11 : b 665
          · have f16 : ¬ c 626 := fun z => u6 ⟨t1, t11, z⟩
            have f18 : ¬ c 775 := fun z => u7 ⟨t1, t11, z⟩
            by_cases t12 : b 775
            · have f15 : ¬ c 481 := fun z => u8 ⟨t1, t12, z⟩
              have f17 : ¬ c 665 := fun z => u9 ⟨t1, t12, z⟩
              have t13 : c 206 := Or.resolve_right d16 (Or.elim · f15 (Or.elim · f16 (Or.elim · f17 f18)))
              have t14 : c 316 := Or.resolve_right d17 (Or.elim · f15 (Or.elim · f16 (Or.elim · f17 f18)))
              have f3 : ¬ a 481 := fun z => u26 ⟨z, t11, t14⟩
              have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d72 f3) t9) f15) (Or.elim · t10 f16)
              exact u36 ⟨t4, t11, t13⟩
            · have t7 : b 206 := Or.resolve_right d7 (Or.elim · t8 (Or.elim · t9 (Or.elim · t10 t12)))
              by_cases t14 : c 316
              · have f3 : ¬ a 481 := fun z => u20 ⟨z, t7, t14⟩
                have f4 : ¬ a 626 := fun z => u30 ⟨z, t7, t14⟩
                have t15 : c 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left d72 f3) t9) (Or.elim · f4 (Or.elim · t10 f16))
                have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d76 f4) t10) f16) (Or.elim · t12 f18)
                exact u50 ⟨t6, t7, t15⟩
              · have t15 : c 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d59 t8) t14) t9) (Or.elim · t10 (Or.elim · f16 (Or.elim · t12 f18)))
                have f2 : ¬ a 316 := fun z => u10 ⟨z, t7, t15⟩
                have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d69 f2) t8) t14) (Or.elim · t10 f16)
                exact u37 ⟨t4, t11, t15⟩
          · have t7 : b 206 := Or.resolve_right d6 (Or.elim · t8 (Or.elim · t9 (Or.elim · t10 t11)))
            have t12 : b 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d11 t8) t9) t10) t11)
            have f15 : ¬ c 481 := fun z => u8 ⟨t1, t12, z⟩
            have f17 : ¬ c 665 := fun z => u9 ⟨t1, t12, z⟩
            by_cases t14 : c 316
            · have f3 : ¬ a 481 := fun z => u20 ⟨z, t7, t14⟩
              have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d73 f3) t9) f15) (Or.elim · t11 f17)
              exact u49 ⟨t5, t12, t14⟩
            · have t16 : c 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d58 t8) t14) t9) f15) t10) (Or.elim · t11 f17)
              have f2 : ¬ a 316 := fun z => u11 ⟨z, t7, t16⟩
              have t3 : a 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d68 f2) t8) t14) (Or.elim · t9 f15)
              exact u29 ⟨t3, t12, t16⟩
  · by_cases t2 : a 316
    · by_cases t7 : b 206
      · have f15 : ¬ c 481 := fun z => u10 ⟨t2, t7, z⟩
        have f16 : ¬ c 626 := fun z => u11 ⟨t2, t7, z⟩
        by_cases t17 : c 665
        · have f9 : ¬ b 481 := fun z => u13 ⟨t2, z, t17⟩
          have f12 : ¬ b 775 := fun z => u19 ⟨t2, z, t17⟩
          have f4 : ¬ a 626 := fun z => u31 ⟨z, t7, t17⟩
          have f6 : ¬ a 775 := fun z => u51 ⟨z, t7, t17⟩
          by_cases t3 : a 481
          · have f14 : ¬ c 316 := fun z => u20 ⟨t3, t7, z⟩
            have f18 : ¬ c 775 := fun z => u21 ⟨t3, t7, z⟩
            have t13 : c 206 := Or.resolve_right d13 (Or.elim · f14 (Or.elim · f15 (Or.elim · f16 f18)))
            have t10 : b 626 := Or.resolve_right (Or.resolve_left d76 f4) (Or.elim · f16 (Or.elim · f6 (Or.elim · f12 f18)))
            exact u14 ⟨t2, t10, t13⟩
          · have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d4 t1) t3) f4) f6
            have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d72 t3) f9) f15) f4) f16
            have t18 : c 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d74 t3) f9) f15) f6) f12)
            exact u15 ⟨t2, t10, t18⟩
        · by_cases t18 : c 775
          · have f10 : ¬ b 626 := fun z => u15 ⟨t2, z, t18⟩
            have f11 : ¬ b 665 := fun z => u17 ⟨t2, z, t18⟩
            have f3 : ¬ a 481 := fun z => u21 ⟨z, t7, t18⟩
            have f5 : ¬ a 665 := fun z => u41 ⟨z, t7, t18⟩
            have t9 : b 481 := Or.resolve_right (Or.resolve_left d73 f3) (Or.elim · f15 (Or.elim · f5 (Or.elim · f11 t17)))
            have t4 : a 626 := Or.resolve_right d75 (Or.elim · f10 (Or.elim · f16 (Or.elim · f5 (Or.elim · f11 t17))))
            exact u35 ⟨t4, t9, t18⟩
          · have t13 : c 206 := Or.resolve_right d16 (Or.elim · f15 (Or.elim · f16 (Or.elim · t17 t18)))
            have t14 : c 316 := Or.resolve_right d17 (Or.elim · f15 (Or.elim · f16 (Or.elim · t17 t18)))
            have f9 : ¬ b 481 := fun z => u12 ⟨t2, z, t13⟩
            have f10 : ¬ b 626 := fun z => u14 ⟨t2, z, t13⟩
            have f3 : ¬ a 481 := fun z => u20 ⟨z, t7, t14⟩
            have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d72 f3) f9) f15) (Or.elim · f10 f16)
            exact u30 ⟨t4, t7, t14⟩
      · by_cases t9 : b 481
        · have f13 : ¬ c 206 := fun z => u12 ⟨t2, t9, z⟩
          have f17 : ¬ c 665 := fun z => u13 ⟨t2, t9, z⟩
          by_cases t5 : a 665
          · have f14 : ¬ c 316 := fun z => u44 ⟨t5, t9, z⟩
            have f16 : ¬ c 626 := fun z => u45 ⟨t5, t9, z⟩
            have t15 : c 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left d12 f13) f14) (Or.elim · f16 f17)
            have t18 : c 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d15 f13) f14) f16) f17)
            have f10 : ¬ b 626 := fun z => u15 ⟨t2, z, t18⟩
            have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d65 t1) t7) f13) (Or.elim · f10 f16)
            exact u35 ⟨t4, t9, t18⟩
          · have t11 : b 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d66 t1) t7) f13) t5) f17
            have f15 : ¬ c 481 := fun z => u16 ⟨t2, t11, z⟩
            have f18 : ¬ c 775 := fun z => u17 ⟨t2, t11, z⟩
            have t14 : c 316 := Or.resolve_right (Or.resolve_left d14 f13) (Or.elim · f15 (Or.elim · f17 f18))
            have t16 : c 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left d16 f13) f15) (Or.elim · f17 f18)
            have f12 : ¬ b 775 := fun z => u18 ⟨t2, z, t16⟩
            have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d67 t1) t7) f13) (Or.elim · f12 f18)
            exact u55 ⟨t6, t9, t16⟩
        · by_cases t10 : b 626
          · have f13 : ¬ c 206 := fun z => u14 ⟨t2, t10, z⟩
            have f18 : ¬ c 775 := fun z => u15 ⟨t2, t10, z⟩
            by_cases t15 : c 481
            · have f11 : ¬ b 665 := fun z => u16 ⟨t2, z, t15⟩
              have f5 : ¬ a 665 := fun z => u47 ⟨z, t10, t15⟩
              have t17 : c 665 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d66 t1) t7) f13) f5) f11)
              have f12 : ¬ b 775 := fun z => u19 ⟨t2, z, t17⟩
              have t8 : b 316 := Or.resolve_right (Or.resolve_left d8 t7) (Or.elim · t9 (Or.elim · f11 f12))
              have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d67 t1) t7) f13) (Or.elim · f12 f18)
              exact u53 ⟨t6, t8, t17⟩
            · have t3 : a 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d64 t1) t7) f13) (Or.elim · t9 t15)
              have f17 : ¬ c 665 := fun z => u24 ⟨t3, t10, z⟩
              have t14 : c 316 := Or.resolve_right (Or.resolve_left d14 f13) (Or.elim · t15 (Or.elim · f17 f18))
              have t16 : c 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left d16 f13) t15) (Or.elim · f17 f18)
              have f12 : ¬ b 775 := fun z => u18 ⟨t2, z, t16⟩
              have t11 : b 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d56 t7) f13) t9) t15) (Or.elim · f17 (Or.elim · f12 f18))
              exact u26 ⟨t3, t11, t14⟩
          · by_cases t11 : b 665
            · have f15 : ¬ c 481 := fun z => u16 ⟨t2, t11, z⟩
              have f18 : ¬ c 775 := fun z => u17 ⟨t2, t11, z⟩
              by_cases t12 : b 775
              · have f16 : ¬ c 626 := fun z => u18 ⟨t2, t12, z⟩
                have f17 : ¬ c 665 := fun z => u19 ⟨t2, t12, z⟩
                have t13 : c 206 := Or.resolve_right d16 (Or.elim · f15 (Or.elim · f16 (Or.elim · f17 f18)))
                have t14 : c 316 := Or.resolve_right d17 (Or.elim · f15 (Or.elim · f16 (Or.elim · f17 f18)))
                have f3 : ¬ a 481 := fun z => u26 ⟨z, t11, t14⟩
                have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d72 f3) t9) f15) (Or.elim · t10 f16)
                exact u36 ⟨t4, t11, t13⟩
              · have t8 : b 316 := Or.resolve_right (Or.resolve_left d7 t7) (Or.elim · t9 (Or.elim · t10 t12))
                by_cases t13 : c 206
                · have f3 : ¬ a 481 := fun z => u22 ⟨z, t8, t13⟩
                  have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d74 f3) t9) f15) (Or.elim · t12 f18)
                  exact u58 ⟨t6, t11, t13⟩
                · have t16 : c 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d55 t7) t13) t9) f15) t10) (Or.elim · t12 f18)
                  have t3 : a 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d64 t1) t7) t13) (Or.elim · t9 f15)
                  exact u27 ⟨t3, t11, t16⟩
            · have t8 : b 316 := Or.resolve_right (Or.resolve_left d6 t7) (Or.elim · t9 (Or.elim · t10 t11))
              have t12 : b 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d10 t7) t9) t10) t11)
              have f16 : ¬ c 626 := fun z => u18 ⟨t2, t12, z⟩
              have f17 : ¬ c 665 := fun z => u19 ⟨t2, t12, z⟩
              by_cases t13 : c 206
              · have f3 : ¬ a 481 := fun z => u22 ⟨z, t8, t13⟩
                have f4 : ¬ a 626 := fun z => u32 ⟨z, t8, t13⟩
                have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d24 t1) t7) f3) t9) f4) t10) t11
                exact u48 ⟨t5, t12, t13⟩
              · have t15 : c 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d54 t7) t13) t9) (Or.elim · t10 (Or.elim · f16 (Or.elim · t11 f17)))
                have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d65 t1) t7) t13) (Or.elim · t10 f16)
                exact u39 ⟨t4, t12, t15⟩
    · by_cases t3 : a 481
      · by_cases t7 : b 206
        · have f14 : ¬ c 316 := fun z => u20 ⟨t3, t7, z⟩
          have f18 : ¬ c 775 := fun z => u21 ⟨t3, t7, z⟩
          by_cases t17 : c 665
          · have f8 : ¬ b 316 := fun z => u23 ⟨t3, z, t17⟩
            have f10 : ¬ b 626 := fun z => u24 ⟨t3, z, t17⟩
            have f4 : ¬ a 626 := fun z => u31 ⟨z, t7, t17⟩
            have t16 : c 626 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d69 t2) f8) f14) f4) f10)
            have f11 : ¬ b 665 := fun z => u27 ⟨t3, z, t16⟩
            have f12 : ¬ b 775 := fun z => u29 ⟨t3, z, t16⟩
            have t9 : b 481 := Or.resolve_right (Or.resolve_left d11 f8) (Or.elim · f10 (Or.elim · f11 f12))
            have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d71 t2) f8) f14) (Or.elim · f12 f18)
            exact u51 ⟨t6, t7, t17⟩
          · by_cases t16 : c 626
            · have f11 : ¬ b 665 := fun z => u27 ⟨t3, z, t16⟩
              have f12 : ¬ b 775 := fun z => u29 ⟨t3, z, t16⟩
              have f5 : ¬ a 665 := fun z => u40 ⟨z, t7, t16⟩
              have t8 : b 316 := Or.resolve_right (Or.resolve_left d70 t2) (Or.elim · f14 (Or.elim · f5 (Or.elim · f11 t17)))
              have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d77 f5) f11) t17) (Or.elim · f12 f18)
              exact u52 ⟨t6, t8, t16⟩
            · have t13 : c 206 := Or.resolve_right d15 (Or.elim · f14 (Or.elim · t16 (Or.elim · t17 f18)))
              have t15 : c 481 := Or.resolve_right (Or.resolve_left d17 f14) (Or.elim · t16 (Or.elim · t17 f18))
              have f8 : ¬ b 316 := fun z => u22 ⟨t3, z, t13⟩
              have f12 : ¬ b 775 := fun z => u28 ⟨t3, z, t13⟩
              have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d71 t2) f8) f14) (Or.elim · f12 f18)
              exact u50 ⟨t6, t7, t15⟩
        · by_cases t8 : b 316
          · have f13 : ¬ c 206 := fun z => u22 ⟨t3, t8, z⟩
            have f17 : ¬ c 665 := fun z => u23 ⟨t3, t8, z⟩
            by_cases t5 : a 665
            · have f15 : ¬ c 481 := fun z => u42 ⟨t5, t8, z⟩
              have f18 : ¬ c 775 := fun z => u43 ⟨t5, t8, z⟩
              have t14 : c 316 := Or.resolve_right (Or.resolve_left d14 f13) (Or.elim · f15 (Or.elim · f17 f18))
              have t16 : c 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left d16 f13) f15) (Or.elim · f17 f18)
              have f11 : ¬ b 665 := fun z => u26 ⟨t3, z, t14⟩
              have f12 : ¬ b 775 := fun z => u29 ⟨t3, z, t16⟩
              have t9 : b 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left d56 t7) f13) (Or.elim · f15 (Or.elim · f11 (Or.elim · f17 (Or.elim · f12 f18))))
              exact u44 ⟨t5, t9, t14⟩
            · have t11 : b 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d66 t1) t7) f13) t5) f17
              have f14 : ¬ c 316 := fun z => u26 ⟨t3, t11, z⟩
              have f16 : ¬ c 626 := fun z => u27 ⟨t3, t11, z⟩
              have t15 : c 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left d12 f13) f14) (Or.elim · f16 f17)
              have t18 : c 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d15 f13) f14) f16) f17)
              have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d36 t1) f13) t2) f14) (Or.elim · f16 (Or.elim · t5 f17))
              exact u33 ⟨t4, t8, t18⟩
          · by_cases t13 : c 206
            · have f12 : ¬ b 775 := fun z => u28 ⟨t3, z, t13⟩
              by_cases t11 : b 665
              · have f14 : ¬ c 316 := fun z => u26 ⟨t3, t11, z⟩
                have f16 : ¬ c 626 := fun z => u27 ⟨t3, t11, z⟩
                have f4 : ¬ a 626 := fun z => u36 ⟨z, t11, t13⟩
                have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d69 t2) t8) f14) f4) f16
                have f17 : ¬ c 665 := fun z => u24 ⟨t3, t10, z⟩
                have f18 : ¬ c 775 := fun z => u25 ⟨t3, t10, z⟩
                have t15 : c 481 := Or.resolve_right (Or.resolve_left d17 f14) (Or.elim · f16 (Or.elim · f17 f18))
                have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d71 t2) t8) f14) (Or.elim · f12 f18)
                exact u57 ⟨t6, t10, t15⟩
              · have t9 : b 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left d8 t7) t8) (Or.elim · t11 f12)
                have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left d9 t7) t8) (Or.elim · t11 f12)
                have f17 : ¬ c 665 := fun z => u24 ⟨t3, t10, z⟩
                have f18 : ¬ c 775 := fun z => u25 ⟨t3, t10, z⟩
                have f5 : ¬ a 665 := fun z => u46 ⟨z, t10, t13⟩
                have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d23 t1) t7) t2) t8) f5) t11) f12
                exact u54 ⟨t6, t9, t13⟩
            · have t14 : c 316 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d63 t1) t7) t13) t2) t8)
              have f11 : ¬ b 665 := fun z => u26 ⟨t3, z, t14⟩
              by_cases t10 : b 626
              · have f17 : ¬ c 665 := fun z => u24 ⟨t3, t10, z⟩
                have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d66 t1) t7) t13) (Or.elim · f11 f17)
                have f18 : ¬ c 775 := fun z => u25 ⟨t3, t10, z⟩
                have f9 : ¬ b 481 := fun z => u44 ⟨t5, z, t14⟩
                have t12 : b 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d8 t7) t8) f9) f11)
                exact u49 ⟨t5, t12, t14⟩
              · have t9 : b 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left d6 t7) t8) (Or.elim · t10 f11)
                have t12 : b 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d9 t7) t8) t10) f11)
                have f16 : ¬ c 626 := fun z => u29 ⟨t3, t12, z⟩
                have t4 : a 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d65 t1) t7) t13) (Or.elim · t10 f16)
                exact u38 ⟨t4, t12, t14⟩
      · by_cases t4 : a 626
        · by_cases t7 : b 206
          · have f14 : ¬ c 316 := fun z => u30 ⟨t4, t7, z⟩
            have f17 : ¬ c 665 := fun z => u31 ⟨t4, t7, z⟩
            by_cases t5 : a 665
            · have f16 : ¬ c 626 := fun z => u40 ⟨t5, t7, z⟩
              have f18 : ¬ c 775 := fun z => u41 ⟨t5, t7, z⟩
              have t13 : c 206 := Or.resolve_right d15 (Or.elim · f14 (Or.elim · f16 (Or.elim · f17 f18)))
              have t15 : c 481 := Or.resolve_right (Or.resolve_left d17 f14) (Or.elim · f16 (Or.elim · f17 f18))
              have f8 : ¬ b 316 := fun z => u32 ⟨t4, z, t13⟩
              have f11 : ¬ b 665 := fun z => u36 ⟨t4, z, t13⟩
              have f12 : ¬ b 775 := fun z => u39 ⟨t4, z, t15⟩
              have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left d61 f8) f14) (Or.elim · f16 (Or.elim · f11 (Or.elim · f17 (Or.elim · f12 f18))))
              exact u46 ⟨t5, t10, t13⟩
            · have t6 : a 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d2 t1) t2) t3) t5)
              have f15 : ¬ c 481 := fun z => u50 ⟨t6, t7, z⟩
              have t13 : c 206 := Or.resolve_right (Or.resolve_left d34 t1) (Or.elim · t2 (Or.elim · f14 (Or.elim · t3 (Or.elim · f15 (Or.elim · t5 f17)))))
              have f8 : ¬ b 316 := fun z => u32 ⟨t4, z, t13⟩
              have t9 : b 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d68 t2) f8) f14) t3) f15
              exact u54 ⟨t6, t9, t13⟩
          · by_cases t8 : b 316
            · have f13 : ¬ c 206 := fun z => u32 ⟨t4, t8, z⟩
              have f18 : ¬ c 775 := fun z => u33 ⟨t4, t8, z⟩
              by_cases t6 : a 775
              · have f16 : ¬ c 626 := fun z => u52 ⟨t6, t8, z⟩
                have f17 : ¬ c 665 := fun z => u53 ⟨t6, t8, z⟩
                have t14 : c 316 := Or.resolve_right (Or.resolve_left d15 f13) (Or.elim · f16 (Or.elim · f17 f18))
                have t15 : c 481 := Or.resolve_right (Or.resolve_left d16 f13) (Or.elim · f16 (Or.elim · f17 f18))
                have f11 : ¬ b 665 := fun z => u37 ⟨t4, z, t15⟩
                have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d66 t1) t7) f13) (Or.elim · f11 f17)
                exact u42 ⟨t5, t8, t15⟩
              · have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d2 t1) t2) t3) t6
                have t12 : b 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d67 t1) t7) f13) t6) f18
                have f14 : ¬ c 316 := fun z => u38 ⟨t4, t12, z⟩
                have t15 : c 481 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d35 t1) f13) t2) f14) t3) (Or.elim · t6 f18)
                exact u39 ⟨t4, t12, t15⟩
            · by_cases t13 : c 206
              · have f11 : ¬ b 665 := fun z => u36 ⟨t4, z, t13⟩
                by_cases t9 : b 481
                · have f17 : ¬ c 665 := fun z => u34 ⟨t4, t9, z⟩
                  have f18 : ¬ c 775 := fun z => u35 ⟨t4, t9, z⟩
                  have f6 : ¬ a 775 := fun z => u54 ⟨z, t9, t13⟩
                  have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d2 t1) t2) t3) f6
                  have f14 : ¬ c 316 := fun z => u44 ⟨t5, t9, z⟩
                  have t12 : b 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d71 t2) t8) f14) f6) f18
                  exact u48 ⟨t5, t12, t13⟩
                · have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d6 t7) t8) t9) f11
                  have t12 : b 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d8 t7) t8) t9) f11)
                  have t5 : a 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d19 t1) t7) t2) t8) t3) t9) f11
                  exact u46 ⟨t5, t10, t13⟩
              · have t14 : c 316 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d63 t1) t7) t13) t2) t8)
                have f12 : ¬ b 775 := fun z => u38 ⟨t4, z, t14⟩
                by_cases t9 : b 481
                · have f17 : ¬ c 665 := fun z => u34 ⟨t4, t9, z⟩
                  have f18 : ¬ c 775 := fun z => u35 ⟨t4, t9, z⟩
                  have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d67 t1) t7) t13) (Or.elim · f12 f18)
                  have f5 : ¬ a 665 := fun z => u44 ⟨z, t9, t14⟩
                  have t11 : b 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d66 t1) t7) t13) f5) f17
                  exact u59 ⟨t6, t11, t14⟩
                · have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d7 t7) t8) t9) f12
                  have t11 : b 665 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left d8 t7) t8) t9) f12
                  have t6 : a 775 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d20 t1) t7) t2) t8) t3) t9) f12
                  exact u56 ⟨t6, t10, t14⟩
        · have t5 : a 665 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d0 t1) t2) t3) t4)
          have t6 : a 775 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d1 t1) t2) t3) t4)
          by_cases t7 : b 206
          · have f16 : ¬ c 626 := fun z => u40 ⟨t5, t7, z⟩
            have f18 : ¬ c 775 := fun z => u41 ⟨t5, t7, z⟩
            have f15 : ¬ c 481 := fun z => u50 ⟨t6, t7, z⟩
            have f17 : ¬ c 665 := fun z => u51 ⟨t6, t7, z⟩
            have t13 : c 206 := Or.resolve_right d16 (Or.elim · f15 (Or.elim · f16 (Or.elim · f17 f18)))
            have t14 : c 316 := Or.resolve_right d17 (Or.elim · f15 (Or.elim · f16 (Or.elim · f17 f18)))
            have f9 : ¬ b 481 := fun z => u44 ⟨t5, z, t14⟩
            have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d72 t3) f9) f15) t4) f16
            exact u46 ⟨t5, t10, t13⟩
          · by_cases t8 : b 316
            · have f15 : ¬ c 481 := fun z => u42 ⟨t5, t8, z⟩
              have f18 : ¬ c 775 := fun z => u43 ⟨t5, t8, z⟩
              have f16 : ¬ c 626 := fun z => u52 ⟨t6, t8, z⟩
              have f17 : ¬ c 665 := fun z => u53 ⟨t6, t8, z⟩
              have t13 : c 206 := Or.resolve_right d16 (Or.elim · f15 (Or.elim · f16 (Or.elim · f17 f18)))
              have t14 : c 316 := Or.resolve_right d17 (Or.elim · f15 (Or.elim · f16 (Or.elim · f17 f18)))
              have f9 : ¬ b 481 := fun z => u44 ⟨t5, z, t14⟩
              have t10 : b 626 := Or.resolve_right (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d72 t3) f9) f15) t4) f16
              exact u46 ⟨t5, t10, t13⟩
            · by_cases t9 : b 481
              · have f14 : ¬ c 316 := fun z => u44 ⟨t5, t9, z⟩
                have t13 : c 206 := Or.resolve_right (Or.resolve_left (Or.resolve_left d63 t1) t7) (Or.elim · t2 (Or.elim · t8 f14))
                exact u54 ⟨t6, t9, t13⟩
              · have t10 : b 626 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d18 t1) t7) t2) t8) t3) t9) t4)
                have f13 : ¬ c 206 := fun z => u46 ⟨t5, t10, z⟩
                have t14 : c 316 := (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left (Or.resolve_left d63 t1) t7) f13) t2) t8)
                exact u56 ⟨t6, t10, t14⟩

theorem count_contradiction {g : Nat} (g2 : 2 ≤ g) (a b c : Nat → Nat)
    (ha : 3*g ≤ total6 a + 3) (hb : 3*g ≤ total6 b + 3) (hc : 3*g ≤ total6 c + 3)
    (bound : ∀ i, a i + b i + c i ≤ g)
    (avoid : ∀ i j k : Nat, i &&& j &&& k = 0 → i ≠ j → i ≠ k → j ≠ k →
      0 < a i → 0 < b j → 0 < c k → False) : False := by
  refine omission_contradiction (present a) (present b) (present c)
    (spread1 g2 a ha (fun i => by have := bound i; omega))
    (spread1 g2 b hb (fun i => by have := bound i; omega))
    (spread1 g2 c hc (fun i => by have := bound i; omega))
    (spread2 g2 a b ha hb (fun i => by have := bound i; omega))
    (spread2 g2 a c ha hc (fun i => by have := bound i; omega))
    (spread2 g2 b c hb hc (fun i => by have := bound i; omega))
    (spread3 g2 a b c ha hb hc bound) ?_
  intro i j k hz hij hik hjk h
  simp only [present, decide_eq_true_eq] at h
  exact avoid i j k hz hij hik hjk h.1 h.2.1 h.2.2

end TripleCover.One
