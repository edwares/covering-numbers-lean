module

public import TripleCover.Frame
public import TripleCover.Ordering

@[expose] public section

/-! Start the two finite searches from arbitrary covers. Under the canonical
row order, every outside point has a mask of at most 9+h bits. Check each
possible mask against the necessary membership and multiplicity conditions. -/
namespace TripleCover.Search
open Finset

namespace Seed

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => count n x + if x.testBit n then 1 else 0

abbrev pairOK (h p r s : ℕ) : Prop :=
  0 < count 13 (r &&& s &&& p) ∧
    (h = 2 → count 13 p = 4 → count 13 (r &&& s &&& p) ≠ 3)

abbrev eligible (h p : ℕ) : Prop :=
  count 13 (a h &&& p) = 3 ∧ count 13 (b h &&& p) = 3 ∧ count 13 (c h &&& p) = 3 ∧
  2+h ≤ count 13 p ∧ pairOK h p (a h) (b h) ∧ pairOK h p (a h) (c h) ∧
  pairOK h p (b h) (c h)

def check (h : ℕ) (D : List ℕ) : Bool :=
  (List.range (2^(9+h))).all fun p => decide (eligible h p → (pack D).testBit p = true)

theorem count_card (n x : ℕ) :
    count n x = (univ.filter fun i : Fin n => x.testBit i.val).card := by
  rw [card_filter, Fin.sum_univ_eq_sum_range (fun j => if x.testBit j then 1 else 0)]
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count, sum_range_succ, ih]

variable {m h : ℕ} {B : Rows m 13} {T : Marks B} {f : Fin 13 ≃ Fin 13}
  {x y : ℕ} {A C : Finset (Fin 13)}

/-- A bit mask records a subset of row positions after relabelling. -/
def Reads (f : Fin 13 ≃ Fin 13) (x : ℕ) (A : Finset (Fin 13)) : Prop :=
  ∀ i : Fin 13, x.testBit i.val = true ↔ f i ∈ A

theorem Reads.inter (hx : Reads f x A) (hy : Reads f y C) :
    Reads f (x &&& y) (A ∩ C) := by
  intro i
  rw [Nat.testBit_and, Bool.and_eq_true, mem_inter, hx i, hy i]

theorem Reads.card (hx : Reads f x A) : count 13 x = A.card := by
  rw [count_card]
  exact card_equiv f fun i => by simpa only [mem_filter,mem_univ,true_and] using hx i

def column (T : Marks B) (h : ℕ) (f : Fin 13 ≃ Fin 13) (u : Pt m) : ℕ :=
  pack (((List.finRange 13).filter fun i => decide (f i ∈ T.projected u)).map Fin.val) % 2^(9+h)

theorem read_column (vis : ∀ i, f i ∈ T.visible ↔ i.val < 9+h) (u : Pt m) :
    Reads f (column T h f u) (T.projected u) := by
  intro i
  rw [column, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, pack_spec,
    List.mem_map]
  constructor
  · rintro ⟨_, j, hj, he⟩
    have eq : j = i := Fin.ext he
    subst j
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  · intro hi
    refine ⟨(vis i).mp (mem_inter.mp hi).1, i, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨by simp, decide_eq_true hi⟩

theorem accepted (hc : T.common.card = h)
    (ha : Reads f (a h) (support B T.x))
    (hb : Reads f (b h) (support B T.y))
    (hd : Reads f (c h) (support B T.z))
    {A : Finset (Fin 13)} (hA : T.Eligible A) {p : ℕ} (hp : Reads f p A) :
    eligible h p := by
  obtain ⟨_, hmin, single, pair⟩ := hA
  have mx : T.x ∈ T.marked := by simp [Marks.marked]
  have my : T.y ∈ T.marked := by simp [Marks.marked]
  have mz : T.z ∈ T.marked := by simp [Marks.marked]
  have good {r s : ℕ} {u v : Pt m} (hr : Reads f r (support B u))
      (hs : Reads f s (support B v)) (hu : u ∈ T.marked) (hv : v ∈ T.marked) (hne : u ≠ v) :
      pairOK h p r s := by
    obtain ⟨pos, ne⟩ := pair u hu v hv hne
    unfold pairOK
    rw [((hr.inter hs).inter hp).card, hp.card, ← hc]
    exact ⟨card_pos.mpr pos, ne⟩
  refine ⟨(ha.inter hp).card.trans (single T.x mx),
    (hb.inter hp).card.trans (single T.y my), (hd.inter hp).card.trans (single T.z mz),
    ?_, good ha hb mx my T.xy, good ha hd mx mz T.xz, good hb hd my mz T.yz⟩
  rw [hp.card, ← hc]
  exact hmin

end Seed

open Seed in
theorem noCase_of_root {h : ℕ} (hh : h = 1 ∨ h = 2) (D : List ℕ)
    (root : Excl h (pack D)) (test : Seed.check h D = true)
    {m : ℕ} (hm : 6 ≤ m) : NoCase m h := by
  intro B hB T hc
  change T.common.card = h at hc
  obtain ⟨f, vis, hx, hy, hz, cap⟩ := T.ordering hB hc hh
  have ha : Reads f (a h) (support B T.x) := fun i => (hx i).symm
  have hb : Reads f (b h) (support B T.y) := fun i => (hy i).symm
  have hd : Reads f (c h) (support B T.z) := fun i => (hz i).symm
  have F : Frame T h (column T h f) := by
    refine ⟨f, vis, cap, ?_, fun u _ => read_column vis u⟩
    intro r hr
    simp only [marks, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨T.x, by simp [Marks.marked], ha⟩
    · exact ⟨T.y, by simp [Marks.marked], hb⟩
    · exact ⟨T.z, by simp [Marks.marked], hd⟩
  apply root T hm hB hc _ F
  intro u hu
  have lt : column T h f u < 2^(9+h) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have test' := List.all_eq_true.mp test (column T h f u) (List.mem_range.mpr lt)
  exact of_decide_eq_true test' (accepted hc ha hb hd (T.eligible hm hB hu) (read_column vis u))

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def seed1 : List ℕ := [15, 29, 43, 57, 71, 85, 99, 113, 206, 220, 234, 248, 302, 316, 358, 372, 397, 425, 453, 481, 542, 570, 598, 626, 651, 665, 707, 721, 775, 789, 803, 817, 910, 924, 938, 952, 966, 980, 994, 1008]

theorem test1 : Seed.check 1 seed1 = true := by decide +kernel

def seed2 : List ℕ := [29, 30, 121, 122, 181, 182, 205, 206, 227, 252, 345, 346, 405, 406, 451, 476, 497, 498, 569, 570, 653, 654, 675, 700, 745, 746, 793, 794, 899, 924, 945, 946, 969, 970, 1077, 1078, 1101, 1102, 1123, 1148, 1253, 1254, 1301, 1302, 1347, 1372, 1393, 1394, 1477, 1478, 1549, 1550, 1571, 1596, 1641, 1642, 1701, 1702, 1795, 1820, 1841, 1842, 1865, 1866, 1925, 1926, 2017, 2018]

theorem test2 : Seed.check 2 seed2 = true := by decide +kernel

end TripleCover.Search
