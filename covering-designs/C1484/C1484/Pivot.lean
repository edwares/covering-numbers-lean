module

public import C1484.Links

/-!
The two units of excess in a hypothetical 23-block covering force
a pair of degree-13 points meeting exactly six times.
-/
@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1484

theorem mult_comm (B : Design) (x y : Label) : mult B x y = mult B y x := by
  unfold mult
  rw [Finset.pair_comm]

theorem mult_self (B : Design) (i : Label) : mult B i i = degree B i := by
  simp [mult,degree]

/-- Including the diagonal gives eight partners per row. -/
theorem mult_total {B : Design} (h : IsCovering 14 8 4 B) (i : Label) :
    ∑ j, mult B j i = degree B i * 8 := by
  change (∑ j, (through B (insert j {i})).card) = _
  rw [countExtension]
  simp only [inter_univ]
  have row : ∀ b ∈ through B {i}, b.card = 8 := fun b hb => h.1 b (mem_filter.mp hb).1
  rw [sum_congr rfl row]
  simp [degree]

def Pivot (B : Design) : Prop :=
  ∃ x y : Label, x ≠ y ∧ degree B x = 13 ∧ degree B y = 13 ∧ mult B x y = 6

/-- If there is no pivot, the sum from each low point to all the
high points is at most seven times the number of high points. -/
theorem lowCap {B : Design} (h : IsCovering 14 8 4 B) (bad : ¬ Pivot B)
    (H : Block) (lows : ∀ j ∈ univ \ H, degree B j = 13)
    {i : Label} (hi : i ∈ univ \ H) :
    ∑ j ∈ H, mult B j i ≤ H.card * 7 := by
  have di := lows i hi
  have each : ∀ j ∈ (univ \ H).erase i, 7 ≤ mult B j i := by
    intro j hj
    obtain ⟨ji,hj'⟩ := mem_erase.mp hj
    have h6 : 6 ≤ mult B j i := pairs h {j,i} (card_pair ji)
    have ne : mult B j i ≠ 6 := fun eq => bad ⟨j,i,ji,lows j hj',di,eq⟩
    omega
  have bound := sum_le_sum each
  rw [sum_const, card_erase_of_mem hi, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin] at bound
  change (14 - H.card - 1)*7 ≤ _ at bound
  have a := sum_erase_add (univ \ H) (fun j => mult B j i) hi
  have b := sum_sdiff (f:=fun j => mult B j i) (subset_univ H)
  rw [mult_self,di] at a
  rw [mult_total h,di] at b
  omega

theorem choosePair (link : LowerBound 13 7 3 13) (twin : LowerBound 12 6 3 15)
    {B : Design} (h : IsCovering 14 8 4 B) (size : B.card = 23) : Pivot B := by
  by_contra bad
  let H := univ.filter fun i : Label => degree B i ≠ 13
  have high : ∀ i ∈ H, 14 ≤ degree B i := by
    intro i hi
    have ne : degree B i ≠ 13 := (mem_filter.mp hi).2
    have := atLeast13 link h i
    omega
  have low : ∀ i ∈ univ \ H, degree B i = 13 := by
    intro i hi
    by_contra ne
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, ne⟩)
  have lowSize : (univ \ H).card = 14 - H.card := by
    rw [card_sdiff_of_subset (subset_univ H)]; simp
  have total := sum_sdiff (f:=degree B) (subset_univ H)
  rw [totalDegree h, size, sum_congr rfl low, sum_const, lowSize] at total
  change (14 - H.card)*13 + (∑ i ∈ H, degree B i) = 23*8 at total
  have minHigh := sum_le_sum high
  rw [sum_const] at minHigh
  change H.card*14 ≤ _ at minHigh
  have caps := sum_le_sum (s:=univ \ H) (fun i hi => lowCap h bad H low hi)
  rw [sum_const, lowSize, sum_comm] at caps
  change (∑ j ∈ H, ∑ i ∈ univ \ H, mult B j i) ≤ (14 - H.card)*(H.card*7) at caps
  have swapped : ∀ j, (∑ i ∈ univ \ H, mult B j i) = ∑ i ∈ univ \ H, mult B i j :=
    fun j => sum_congr rfl (fun i _ => mult_comm B j i)
  simp_rw [swapped] at caps
  have row (x : Label) : (∑ i ∈ univ \ H, mult B i x) + (∑ i ∈ H, mult B i x) =
      degree B x * 8 := by
    rw [sum_sdiff (subset_univ H), mult_total h]
  have cases : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 := by omega
  rcases cases with h0 | h1 | h2
  · rw [card_eq_zero.mp h0] at total
    simp at total
  · obtain ⟨x,hx⟩ := card_eq_one.mp h1
    have rx := row x
    rw [hx, sum_singleton, mult_self] at rx
    rw [h1, hx, sum_singleton] at total
    rw [h1, hx, sum_singleton] at caps
    omega
  · obtain ⟨x,y,xy,he⟩ := card_eq_two.mp h2
    have dx := high x (by rw [he]; simp)
    have dy := high y (by rw [he]; simp)
    rw [h2, he, sum_pair xy] at total
    have cap := noTwin twin h xy (by omega)
    have rx := row x
    have ry := row y
    rw [he, sum_pair xy, mult_self, mult_comm B y x] at rx
    rw [he, sum_pair xy, mult_self] at ry
    rw [h2, he, sum_pair xy] at caps
    omega

end C1484
