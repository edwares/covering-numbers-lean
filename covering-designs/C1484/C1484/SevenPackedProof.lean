module

public import C1484.SevenPacked

@[expose] public section
open Finset
namespace C1484.Seven.Packed

def bit (b w : ℕ) : ℕ := (w.testBit b).toNat

def value (b : ℕ) (s : Counter) : ℕ :=
  bit b s.a + 2 * bit b s.b + 4 * bit b s.c + 8 * bit b s.d + 16 * bit b s.e

theorem bit_add (b x y : ℕ) :
    bit b (x ^^^ y) + 2 * bit b (x &&& y) = bit b x + bit b y := by
  simp only [bit, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit b <;> cases y.testBit b <;> decide

theorem push_le (b x : ℕ) (s : Counter) :
    value b (push x s) ≤ bit b x + value b s := by
  have h1 := bit_add b x s.a
  have h2 := bit_add b (x &&& s.a) s.b
  have h3 := bit_add b (x &&& s.a &&& s.b) s.c
  have h4 := bit_add b (x &&& s.a &&& s.b &&& s.c) s.d
  have h5 := bit_add b (x &&& s.a &&& s.b &&& s.c &&& s.d) s.e
  unfold value push
  dsimp
  omega

theorem count_le (b : ℕ) (l : List ℕ) :
    value b (count l) ≤ (l.map (bit b)).sum := by
  induction l with
  | nil => simp [value, count, zero, bit]
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (push_le b x (count l)).trans (Nat.add_le_add_left ih _)

theorem count_points (b : ℕ) (f : Point → ℕ) :
    value b (count ((List.finRange 12).map f)) ≤ ∑ i : Point, bit b (f i) := by
  have h := count_le b ((List.finRange 12).map f)
  rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange 12), List.toFinset_finRange] at h
  exact h

theorem bits (b : ℕ) (s : Counter) :
    1 * bit b (ge1 s) ≤ value b s ∧ 3 * bit b (ge3 s) ≤ value b s ∧
    7 * bit b (ge7 s) ≤ value b s ∧ 8 * bit b (ge8 s) ≤ value b s ∧
    15 * bit b (ge15 s) ≤ value b s := by
  simp only [ge1, ge3, ge7, ge8, ge15, value, bit, Nat.testBit_or, Nat.testBit_and]
  cases s.a.testBit b <;> cases s.b.testBit b <;> cases s.c.testBit b <;>
    cases s.d.testBit b <;> cases s.e.testBit b <;> decide

theorem bound_bit (b w : ℕ) : bit b w ≤ 1 := by
  unfold bit
  cases w.testBit b <;> decide

theorem pair_round (b : ℕ) (s : Counter) :
    bit b (ge1 s) + bit b (ge7 s) ≤ (value b s + 5) / 6 := by
  have := bits b s
  have a := bound_bit b (ge1 s)
  have c := bound_bit b (ge7 s)
  omega

theorem point_round (b : ℕ) (s : Counter) :
    2 * bit b (ge8 s) + bit b (ge15 s) ≤ (value b s + 6) / 7 := by
  have := bits b s
  have a := bound_bit b (ge8 s)
  have c := bound_bit b (ge15 s)
  by_cases h : bit b (ge8 s) = 0 <;> by_cases h' : bit b (ge15 s) = 0 <;> omega

end C1484.Seven.Packed
