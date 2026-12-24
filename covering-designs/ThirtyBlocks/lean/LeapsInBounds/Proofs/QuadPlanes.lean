module
public import LeapsInBounds.Statements.CoveringDesign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Four infinite upper bounds using 30 positions. A mask encodes a point
in the projective construction. Append copies of one fixed period. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadPlanes
open Finset LeapsInBounds.CoveringDesign

private def masks : List ℕ := [
    357935786, 214813900, 214774579, 644245094, 644258201, 821115964, 821150659,
    442144406, 442132841, 856503244, 856542259, 430348646, 430335641, 254919484,
    254885059, 630876566, 630888041, 63172848, 694770266, 714429866, 714451541,
    694789541, 380216666, 380197541]

private def seed (p : Fin 4) : List ℕ :=
  [[
    357935786, 214813900, 214774579, 644245094, 644258201, 821115964, 821150659,
    442144406, 442132841, 856503244, 856542259, 430348646, 430335641, 254919484,
    254885059, 630876566, 630888041],
   [
    357935786, 214813900, 644245094, 644258201, 644245094, 63172848, 694770266,
    821115964, 821150659, 821115964, 442144406, 442132841, 442144406, 714429866,
    714451541, 856503244, 856542259, 430348646, 430335641, 430348646, 430335641,
    254919484, 254885059, 630876566, 630888041],
   [
    357935786, 214813900, 644245094, 644258201, 644245094, 694770266, 694789541,
    821115964, 821150659, 442144406, 442132841, 442144406, 442132841, 714429866,
    714451541, 856503244, 856542259, 430348646, 430335641, 430348646, 430335641,
    380216666, 380197541, 254919484, 254885059, 630876566, 630888041, 630876566,
    630888041],
   [
    357935786, 214813900, 214774579, 644245094, 644258201, 644245094, 644258201,
    694770266, 694789541, 821115964, 821150659, 442144406, 442132841, 442144406,
    442132841, 714429866, 714451541, 856503244, 856542259, 430348646, 430335641,
    430348646, 430335641, 380216666, 380197541, 254919484, 254885059, 630876566,
    630888041, 630876566, 630888041]][p.val]?.getD []

private def period : List ℕ := [
    214813900, 214774579, 644245094, 644258201, 821115964, 821150659, 442144406,
    442132841, 856503244, 856542259, 430348646, 430335641, 254919484, 254885059,
    630876566, 630888041]

private def atIndex (L : List ℕ) (i : ℕ) := L[i]?.getD 357935786
private def label (p : Fin 4) (i : ℕ) :=
  if i < (seed p).length then atIndex (seed p) i
  else atIndex period ((i - (seed p).length) % 16)

private theorem mem (p : Fin 4) (i : ℕ) : label p i ∈ masks := by
  have h : ∀ j : Fin 16, atIndex period j.val ∈ masks := by decide +kernel
  have e : ∀ p : Fin 4, (seed p).length ≤ 31 := by decide +kernel
  have g : ∀ p : Fin 4, ∀ j : Fin 31, atIndex (seed p) j.val ∈ masks := by decide +kernel
  unfold label
  split
  · rename_i hi
    exact g p ⟨i,lt_of_lt_of_le hi (e p)⟩
  · exact h ⟨_,Nat.mod_lt _ (by decide)⟩

-- Check multisets rather than ordered words. If the head occurs anywhere,
-- put one such occurrence first. The remaining arguments can repeat it.
private def one (m : ℕ) (L : List ℕ) := L.all fun a => (m &&& a) != 0

private theorem okOne {L : List ℕ} {m a : ℕ} (h : one m L = true) (ha : a ∈ L) :
    m &&& a ≠ 0 := by
  exact bne_iff_ne.mp (List.all_eq_true.mp h _ ha)

private theorem swap (x y z : ℕ) : (x &&& y &&& z) = (x &&& z &&& y) := by
  rw [Nat.and_assoc, Nat.and_comm y, ← Nat.and_assoc]

private def two (m : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => one (m &&& x) (x::xs) && two m xs

private theorem okTwo {L : List ℕ} {m a b : ℕ} (h : two m L = true)
    (ha : a ∈ L) (hb : b ∈ L) :
    m &&& a &&& b ≠ 0 := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp (show (one (m &&& x) (x::xs) && two m xs) = true from h)
    rcases List.mem_cons.mp ha with eq|ra
    · rw [eq]
      exact okOne top hb
    rcases List.mem_cons.mp hb with eq|rb
    · rw [eq, swap m a x]
      exact okOne top ha
    exact ih rest ra rb

private def three (m : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => two (m &&& x) (x::xs) && three m xs

private theorem okThree {L : List ℕ} {m a b c : ℕ} (h : three m L = true)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    m &&& a &&& b &&& c ≠ 0 := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp (show (two (m &&& x) (x::xs) && three m xs) = true from h)
    rcases List.mem_cons.mp ha with eq|ra
    · rw [eq]
      exact okTwo top hb hc
    rcases List.mem_cons.mp hb with eq|rb
    · rw [eq, swap m a x]
      exact okTwo top ha hc
    rcases List.mem_cons.mp hc with eq|rc
    · rw [eq, swap (m &&& a) b x, swap m a x]
      exact okTwo top ha hb
    exact ih rest ra rb rc

private def four (m : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => three (m &&& x) (x::xs) && four m xs

private theorem okFour {L : List ℕ} {m a b c d : ℕ} (h : four m L = true)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) :
    m &&& a &&& b &&& c &&& d ≠ 0 := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp (show (three (m &&& x) (x::xs) && four m xs) = true from h)
    rcases List.mem_cons.mp ha with eq|ra
    · rw [eq]
      exact okThree top hb hc hd
    rcases List.mem_cons.mp hb with eq|rb
    · rw [eq, swap m a x]
      exact okThree top ha hc hd
    rcases List.mem_cons.mp hc with eq|rc
    · rw [eq, swap (m &&& a) b x, swap m a x]
      exact okThree top ha hb hd
    rcases List.mem_cons.mp hd with eq|rd
    · rw [eq, swap (m &&& a &&& b) c x, swap (m &&& a) b x, swap m a x]
      exact okThree top ha hb hc
    exact ih rest ra rb rc rd

private theorem intersect (p : Fin 4) (a b c d : ℕ) :
    ∃ r : Fin 30, (label p a).testBit r.val ∧ (label p b).testBit r.val ∧
      (label p c).testBit r.val ∧ (label p d).testBit r.val := by
  have cert : four (2^30-1) masks = true := by decide +kernel
  have hn := okFour cert (mem p a) (mem p b) (mem p c) (mem p d)
  have lt : (2^30-1 &&& label p a &&& label p b &&& label p c &&& label p d) < 2 ^ 30 :=
    lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left
      (lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left (by decide))))
  refine ⟨⟨_, (Nat.log2_lt hn).mpr lt⟩, ?_⟩
  have h := Nat.testBit_log2 hn
  simp only [Nat.testBit_and, Bool.and_eq_true, and_assoc] at h
  exact h.2

private def entry (l : ℕ → ℕ) (r i : ℕ) := if (l i).testBit r then 1 else 0
private def count (l : ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count l r n + entry l r n

private def cap (p : Fin 4) := ((seed p).length + 1) / 2
private theorem base (p : Fin 4) (r : Fin 30) :
    count (label p) r.val (seed p).length ≤ cap p := by
  revert p r
  decide +kernel

private theorem step (r : Fin 30) :
    count (atIndex period) r.val 16 ≤ 8 := by
  revert r
  decide +kernel

private theorem sum_count (l : ℕ → ℕ) (r n : ℕ) :
    ∑ i ∈ range n, entry l r i = count l r n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [sum_range_succ, ih, count]

private theorem full (p : Fin 4) (r : Fin 30) (n : ℕ) :
    count (label p) r.val ((seed p).length+16*n) ≤ cap p+8*n := by
  induction n with
  | zero => simpa using base p r
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← sum_count, sum_range_add, sum_count, Nat.mul_succ, ← Nat.add_assoc]
    apply Nat.add_le_add ih
    have he (x : ℕ) (hx : x ∈ range 16) :
        entry (label p) r.val ((seed p).length+16*n+x) = entry (atIndex period) r.val x := by
      have hx' := mem_range.mp hx
      unfold entry label
      rw [ite_eq_right (by omega : ¬ (seed p).length+16*n+x < (seed p).length), show (seed p).length+16*n+x-(seed p).length = 16*n+x by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
    rw [sum_congr rfl he, sum_count]
    exact step r

variable (p : Fin 4)

private def raw (p : Fin 4) (v : ℕ) (r : Fin 30) : Finset (Fin v) :=
  univ.filter fun x => (label p x.val).testBit r.val

private theorem raw_card (v : ℕ) (r : Fin 30) : (raw p v r).card = count (label p) r.val v := by
  have im : (univ : Finset (Fin v)).image Fin.val = range v := by
    ext i
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact x.isLt
    · intro hi
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← sum_count, ← im, sum_image Fin.val_injective.injOn]
  exact card_filter _ _

private theorem pad {v k : ℕ} (hv : k ≤ v)
    (hc : ∀ r : Fin 30, count (label p) r.val v ≤ k) : UpperBound v k 4 30 := by
  have aux (r : Fin 30) : ∃ u : Finset (Fin v), raw p v r ⊆ u ∧ u.card = k := by
    obtain ⟨u, h, _, c⟩ := exists_subsuperset_card_eq (subset_univ (raw p v r))
      (show (raw p v r).card ≤ k by rw [raw_card]; exact hc r)
      (by simpa using hv)
    exact ⟨u,h,c⟩
  let f (r : Fin 30) := Classical.choose (aux r)
  have spec (r : Fin 30) : raw p v r ⊆ f r ∧ (f r).card = k := Classical.choose_spec (aux r)
  refine ⟨univ.image f, ⟨?_, ?_⟩, card_image_le.trans (by simp)⟩
  · intro b hb
    obtain ⟨r, _, rfl⟩ := mem_image.mp hb
    exact (spec r).2
  · intro t ht
    obtain ⟨a,b,c,d,_,_,_,_,_,_,rfl⟩ := card_eq_four.mp ht
    obtain ⟨r,ha,hb,hc,hd⟩ := intersect p a.val b.val c.val d.val
    refine ⟨f r, mem_image_of_mem _ (mem_univ _), Subset.trans ?_ (spec r).1⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> apply mem_filter.mpr <;> exact ⟨mem_univ _, by assumption⟩

private theorem periodic (n : ℕ) :
    UpperBound ((seed p).length+16*n) (cap p+8*n) 4 30 := by
  have h : ∀ q : Fin 4, cap q ≤ (seed q).length := by decide +kernel
  exact pad p (Nat.add_le_add (h p) (by omega)) (fun r => full p r n)

theorem series1 (n : ℕ) : UpperBound (17+16*n) (9+8*n) 4 30 := periodic 0 n
theorem series9 (n : ℕ) : UpperBound (25+16*n) (13+8*n) 4 30 := periodic 1 n
theorem series13 (n : ℕ) : UpperBound (29+16*n) (15+8*n) 4 30 := periodic 2 n
theorem series15 (n : ℕ) : UpperBound (31+16*n) (16+8*n) 4 30 := periodic 3 n
theorem upper_33_17_4 : UpperBound 33 17 4 30 := series1 1
theorem upper_41_21_4 : UpperBound 41 21 4 30 := series9 1
theorem upper_45_23_4 : UpperBound 45 23 4 30 := series13 1
theorem upper_49_25_4 : UpperBound 49 25 4 30 := series1 2
theorem upper_57_29_4 : UpperBound 57 29 4 30 := series9 2
theorem upper_61_31_4 : UpperBound 61 31 4 30 := series13 2
theorem upper_65_33_4 : UpperBound 65 33 4 30 := series1 3
theorem upper_73_37_4 : UpperBound 73 37 4 30 := series9 3
theorem upper_89_45_4 : UpperBound 89 45 4 30 := series9 4
theorem upper_93_47_4 : UpperBound 93 47 4 30 := series13 4
theorem upper_95_48_4 : UpperBound 95 48 4 30 := series15 4
theorem upper_97_49_4 : UpperBound 97 49 4 30 := series1 5

end LeapsInBounds.Proofs.QuadPlanes

