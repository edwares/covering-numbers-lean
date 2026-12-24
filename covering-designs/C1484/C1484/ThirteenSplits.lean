module

public import C1484.ThirteenDegrees

/-!
An integer substitute for the sign-vector argument. Each ordered pair
of different low columns is separated in the specified direction on
three rows. Flipping any columns preserves this number.
-/

@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1484.T13

/-- Flip the column if necessary to make row a a one. -/
def oriented (B : Rows) (a : Row) (i : P) :=
  if i ∈ a then col B i else B \ col B i

theorem orient_mem {B : Rows} (a : Row) {b : Row} (hb : b ∈ B) (i : P) :
    b ∈ oriented B a i ↔ decide (i ∈ a) = decide (i ∈ b) := by
  by_cases hi : i ∈ a <;> simp [oriented, hi, col, hb]

theorem orient_sub (B : Rows) (a : Row) (i : P) : oriented B a i ⊆ B := by
  unfold oriented
  split
  · exact sub B i
  · exact sdiff_subset

theorem separation {B : Rows} (h : Cover B) (size : B.card = 12) (a : Row)
    {i j : P} (hi : i ∈ low B) (hj : j ∈ low B) (ij : i ≠ j) :
    (oriented B a i \ oriented B a j).card = 3 := by
  have ci : (col B i).card = 6 := low_iff.mp hi
  have cj : (col B j).card = 6 := low_iff.mp hj
  have p : (col B i ∩ col B j).card = 3 := low_pair h hi ij
  have pi := sub B i
  have pj := sub B j
  unfold oriented
  split <;> split
  · rw [card_sdiff, inter_comm, p, ci]
  · have eq : col B i \ (B \ col B j) = col B i ∩ col B j := by
      ext b
      have : b ∈ col B i → b ∈ B := fun hb => pi hb
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [eq,p]
  · have eq : (B \ col B i) \ col B j = B \ (col B i ∪ col B j) := by
      ext b
      simp only [mem_sdiff, mem_union]
      tauto
    rw [eq, card_sdiff_of_subset (union_subset pi pj), size]
    have := card_union_add_card_inter (col B i) (col B j)
    omega
  · have eq : (B \ col B i) \ (B \ col B j) = col B j \ col B i := by
      ext b
      have : b ∈ col B j → b ∈ B := fun hb => pj hb
      simp only [mem_sdiff]
      tauto
    rw [eq, card_sdiff, p, cj]

def cuts (L : Row) (f : P → Rows) (b : Row) :=
  (L.filter (fun i => b ∈ f i)).card * (L.filter (fun i => b ∉ f i)).card

theorem cut_expand (L : Row) (f : P → Rows) (b : Row) :
    cuts L f b = ∑ i ∈ L, ∑ j ∈ L, if b ∈ f i \ f j then 1 else 0 := by
  unfold cuts
  simp only [card_eq_sum_ones, sum_filter, sum_mul_sum, mem_sdiff]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  by_cases hi : b ∈ f i <;> by_cases hj : b ∈ f j <;> simp [hi,hj]

theorem cut_sum {B : Rows} (h : Cover B) (size : B.card = 12)
    (a : Row) {L : Row} (lowL : L ⊆ low B) :
    ∑ b ∈ B, cuts L (oriented B a) b = L.card * ((L.card - 1)*3) := by
  let f := oriented B a
  have one (i j : P) :
      (∑ b ∈ B, if b ∈ f i \ f j then (1:ℕ) else 0) = (f i \ f j).card := by
    rw [sum_ite_mem, inter_eq_right.mpr (sdiff_subset.trans (orient_sub B a i))]
    simp [f]
  have row (i : P) (hi : i ∈ L) : (∑ j ∈ L, (f i \ f j).card) = (L.card-1)*3 := by
    have eq : ∀ j ∈ L.erase i, (f i \ f j).card = 3 := by
      intro j hj
      obtain ⟨ne,hj'⟩ := mem_erase.mp hj
      exact separation h size a (lowL hi) (lowL hj') ne.symm
    have s := sum_erase_add L (fun j => (f i \ f j).card) hi
    rw [sum_congr rfl eq, sum_const, card_erase_of_mem hi, Nat.nsmul_eq_mul] at s
    simpa using s.symm
  calc
    _ = ∑ i ∈ L, ∑ b ∈ B, ∑ j ∈ L, if b ∈ f i \ f j then 1 else 0 := by
      simp_rw [cut_expand]
      exact sum_comm
    _ = ∑ _i ∈ L, ((L.card-1)*3) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [sum_comm]
      simp_rw [one]
      exact row i hi
    _ = _ := by simp

/-- On an aligned row every oriented column has the same bit. -/
def Aligned (L : Row) (f : P → Rows) (W : Rows) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, ∀ b ∈ W, (b ∈ f i ↔ b ∈ f j)

theorem no_alignment {B : Rows} (h : Cover B) (size : B.card = 12)
    (a : Row) {L : Row} (lowL : L ⊆ low B) {W : Rows} (hw : W ⊆ B)
    (sz : (L.card = 3 ∧ W.card = 4) ∨ (L.card = 7 ∧ W.card = 2)) :
    ¬ Aligned L (oriented B a) W := by
  intro aligned
  let f := oriented B a
  have zero : ∀ b ∈ W, cuts L f b = 0 := by
    intro b hb
    rw [cut_expand]
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have same : b ∈ f i ↔ b ∈ f j := aligned i hi j hj b hb
    simp [mem_sdiff, same]
  let bound : ℕ := if L.card = 3 then 2 else 12
  have le : ∀ b ∈ B \ W, cuts L f b ≤ bound := by
    intro b _
    let x := (L.filter (fun i => b ∈ f i)).card
    let y := (L.filter (fun i => b ∉ f i)).card
    have total : x + y = L.card := card_filter_add_card_filter_not _
    change x * y ≤ bound
    have finite : ∀ u v : Fin 8, (u.val + v.val = 3 → u.val * v.val ≤ 2) ∧
        (u.val + v.val = 7 → u.val * v.val ≤ 12) := by decide
    have cert := finite ⟨x,by omega⟩ ⟨y,by omega⟩
    change (x + y = 3 → x*y ≤ 2) ∧ (x + y = 7 → x*y ≤ 12) at cert
    unfold bound
    split <;> omega
  have eq := sum_sdiff (f:=cuts L f) hw
  have capacity := sum_le_sum le
  rw [sum_const, Nat.nsmul_eq_mul, card_sdiff_of_subset hw, size] at capacity
  rw [sum_eq_zero zero, Nat.add_zero, cut_sum h size a lowL] at eq
  rw [eq] at capacity
  unfold bound at capacity
  rcases sz with ⟨m,r⟩|⟨m,r⟩ <;> simp [m,r] at capacity

end C1484.T13
