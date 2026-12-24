module

public import C1484.ThirteenPatterns

/-!
The high-degree pair argument and the sharp link obstruction.
Given a pair of high points, separate the rows into those containing
both, neither, only the first, and only the second. Every low point is
equally frequent in the first two groups, and in the last two groups.
-/

@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1484.T13

theorem deg_of_col (B : Rows) (i x : P) : deg (col B x) i = meet B i x := by
  have eq : col (col B x) i = col B i ∩ col B x := by
    ext b
    simp only [col,mem_filter,mem_inter]
    tauto
  exact congrArg card eq

theorem deg_union_add (X Y : Rows) (i : P) :
    deg (X ∪ Y) i + deg (X ∩ Y) i = deg X i + deg Y i := by
  have u : col (X ∪ Y) i = col X i ∪ col Y i := by
    ext b
    simp only [col,mem_filter,mem_union]
    tauto
  have v : col (X ∩ Y) i = col X i ∩ col Y i := by
    ext b
    simp only [col,mem_filter,mem_inter]
    tauto
  unfold deg
  rw [u,v,card_union_add_card_inter]

theorem deg_diff (X Y : Rows) (i : P) : deg (X \ Y) i + deg (X ∩ Y) i = deg X i := by
  have u : col (X \ Y) i = col X i \ col Y i := by
    ext b
    simp only [col,mem_filter,mem_sdiff]
    tauto
  have v : col (X ∩ Y) i = col X i ∩ col Y i := by
    ext b
    simp only [col,mem_filter,mem_inter]
    tauto
  unfold deg
  rw [u,v,card_sdiff_add_card_inter]

theorem high_pair {B : Rows} (h : Cover B) (size : B.card = 12)
    {x y : P} (hx : x ∈ high B) (hy : y ∈ high B) :
    meet B x y = 4 ∨ meet B x y = 7 := by
  let X := col B x
  let Y := col B y
  have cx : X.card = 7 := high_degree h size hx
  have cy : Y.card = 7 := high_degree h size hy
  by_cases xy : x = y
  · subst y
    right
    simpa [meet] using cx
  have min : 3 ≤ (X ∩ Y).card := pair_min h xy
  have max : (X ∩ Y).card ≤ 7 := (card_le_card inter_subset_left).trans cx.le
  have counts (i : P) (hi : i ∈ low B) : deg X i = 3 ∧ deg Y i = 3 := by
    dsimp only [X,Y]
    rw [deg_of_col,deg_of_col,low_pair h hi (different hi hx),low_pair h hi (different hi hy)]
    exact ⟨rfl,rfl⟩
  have u : X ∪ Y ⊆ B := union_subset (sub B x) (sub B y)
  have excl3 : (X ∩ Y).card ≠ 3 := by
    intro three
    have one : (B \ (X ∪ Y)).card = 1 := by
      rw [card_sdiff_of_subset u,size]
      have := card_union_add_card_inter X Y
      omega
    have hw : (B \ (X ∪ Y)) ∪ (X ∩ Y) ⊆ B :=
      union_subset sdiff_subset (inter_subset_left.trans (sub B x))
    have dis : Disjoint (B \ (X ∪ Y)) (X ∩ Y) := by
      exact disjoint_left.mpr fun _ ha hb =>
        (mem_sdiff.mp ha).2 (mem_union.mpr (.inl (mem_inter.mp hb).1))
    apply no_one_three h size hw dis one three
    intro i hi
    constructor
    · have a := deg_diff B (X ∪ Y) i
      rw [inter_eq_right.mpr u,low_iff.mp hi] at a
      have b := deg_union_add X Y i
      rw [(counts i hi).1,(counts i hi).2] at b
      omega
    · obtain ⟨b,hb,bi,bx,by'⟩ := triple h (different hi hx) (different hi hy) xy
      exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨hb,bx⟩,
        mem_filter.mpr ⟨hb,by'⟩⟩,bi⟩⟩
  have hw : (X \ Y) ∪ (Y \ X) ⊆ B :=
    union_subset (sdiff_subset.trans (sub B x)) (sdiff_subset.trans (sub B y))
  have dis : Disjoint (X \ Y) (Y \ X) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have same (i : P) (hi : i ∈ low B) : deg (X \ Y) i = deg (Y \ X) i := by
    have a := deg_diff X Y i
    have b := deg_diff Y X i
    rw [inter_comm] at b
    obtain ⟨p,q⟩ := counts i hi
    omega
  have a := card_sdiff_add_card_inter X Y
  have b := card_sdiff_add_card_inter Y X
  rw [inter_comm] at b
  have excl5 : (X ∩ Y).card ≠ 5 :=
    fun _ => no_two_two h size hw dis (by omega) (by omega) same
  have excl6 : (X ∩ Y).card ≠ 6 :=
    fun _ => no_one_one h size hw dis (by omega) (by omega) same
  change (X ∩ Y).card = 4 ∨ (X ∩ Y).card = 7
  omega

/-- Include the diagonal. The six high entries total 28, but every
one is congruent to 1 modulo 3. -/
theorem no_twelve {B : Rows} (h : Cover B) (size : B.card = 12) : False := by
  obtain ⟨l,u⟩ := sizes h size
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (high B).card by omega)
  have lo : ∀ i ∈ low B, meet B x i = 3 := by
    intro i hi
    unfold meet
    rw [inter_comm]
    exact low_pair h hi (different hi hx)
  have s := sum_sdiff (f:=meet B x) (subset_univ (low B))
  rw [pair_sum h,high_degree h size hx,sum_congr rfl lo,sum_const,l,Nat.nsmul_eq_mul] at s
  have total : (∑ j ∈ high B, meet B x j) = 28 := by
    unfold high
    omega
  have d : 3 ∣ ∑ j ∈ high B, (meet B x j + 2) := by
    apply dvd_sum
    intro j hj
    rcases high_pair h size hx hj with e|e <;> rw [e] <;> decide
  rw [sum_add_distrib,total,sum_const,u,Nat.nsmul_eq_mul] at d
  omega

end C1484.T13

/-- The link lower bound used at each point of a quadruple covering. -/
theorem C1484.thirteen : LowerBound 13 7 3 13 := by
  intro B h
  by_contra small
  exact C1484.T13.no_twelve h (C1484.T13.twelve_rows h (by omega))
