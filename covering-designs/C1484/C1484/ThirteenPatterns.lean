module

public import C1484.ThirteenSplits

/-!
Three possible patterns on four distinguished rows, up to column flips.
In the 1+3 case each low point occurs once per group. In the 2+2 case
it occurs equally often on both sides. Both force forbidden alignment.
-/

@[expose] public section
open Finset
namespace C1484.T13

def bit (i : P) (a : Row) := decide (i ∈ a)

/-- Record which of the last three bits agrees with the first.
In the constant case choose the first option. -/
def tag (a b c : Bool) : Fin 3 := if b = a then 0 else if c = a then 1 else 2

abbrev valid (m a b c d : Bool) : Prop :=
  (m = true ∧ a.toNat + b.toNat = c.toNat + d.toNat) ∨
  (m = false ∧ a.toNat = 1 ∧ b.toNat + c.toNat + d.toNat = 1)

theorem tag_sound : ∀ (m a b c d w x y z : Bool),
    valid m a b c d → valid m w x y z → tag a b c = tag w x y →
    ((a=b ↔ w=x) ∧ (a=c ↔ w=y) ∧ (a=d ↔ w=z)) := by decide +kernel

theorem three_same {S : Row} (n : S.card = 7) (f : P → Fin 3) :
    ∃ t, 3 ≤ (S.filter fun i => f i = t).card := by
  by_contra no
  have le : ∀ t ∈ (univ : Finset (Fin 3)), (S.filter fun i => f i = t).card ≤ 2 := by
    intro t _
    by_contra gt
    exact no ⟨t,by omega⟩
  have eq := card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=f)
    (by intro i _; exact mem_univ _)
  have bound := sum_le_sum le
  rw [← eq,n,sum_const,card_univ,Fintype.card_fin] at bound
  exact (by decide : ¬ (7:ℕ) ≤ 3 • (2:ℕ)) bound

theorem no_four {B : Rows} (h : Cover B) (size : B.card = 12)
    (m : Bool) (a b c d : Row) (hw : ({a,b,c,d} : Rows) ⊆ B)
    (n : ({a,b,c,d} : Rows).card = 4)
    (ok : ∀ i ∈ low B, valid m (bit i a) (bit i b) (bit i c) (bit i d)) : False := by
  let f := fun i => tag (bit i a) (bit i b) (bit i c)
  obtain ⟨t,large⟩ := three_same (sizes h size).1 f
  obtain ⟨L,hL,sz⟩ := exists_subset_card_eq large
  have lowL : L ⊆ low B := hL.trans (filter_subset _ _)
  apply no_alignment h size a lowL hw (.inl ⟨sz,n⟩)
  intro i hi j hj r hr
  have e : f i = f j := (mem_filter.mp (hL hi)).2.trans (mem_filter.mp (hL hj)).2.symm
  obtain ⟨eb,ec,ed⟩ := tag_sound m _ _ _ _ _ _ _ _ (ok i (lowL hi)) (ok j (lowL hj)) e
  rw [orient_mem a (hw hr) i,orient_mem a (hw hr) j]
  change bit i a = bit i r ↔ bit j a = bit j r
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · simp
  · exact eb
  · exact ec
  · exact ed

theorem deg_single (a : Row) (i : P) : deg {a} i = (bit i a).toNat := by
  rw [deg,col,card_eq_sum_ones,sum_filter,sum_singleton]
  by_cases hi : i ∈ a <;> simp [bit,hi]

theorem deg_insert {a : Row} {F : Rows} (ha : a ∉ F) (i : P) :
    deg (insert a F) i = (bit i a).toNat + deg F i := by
  unfold deg col bit
  rw [filter_insert]
  by_cases hi : i ∈ a <;> simp [hi,ha,Nat.add_comm]

theorem deg_two {a b : Row} (ab : a ≠ b) (i : P) :
    deg {a,b} i = (bit i a).toNat + (bit i b).toNat := by
  rw [deg_insert (by simpa using ab : a ∉ ({b} : Rows)), deg_single]

theorem deg_three {a b c : Row} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (i : P) :
    deg {a,b,c} i = (bit i a).toNat + (bit i b).toNat + (bit i c).toNat := by
  rw [deg_insert (by simp [ab,ac] : a ∉ ({b,c} : Rows)), deg_two bc, Nat.add_assoc]

theorem no_one_three {B : Rows} (h : Cover B) (size : B.card = 12)
    {S T : Rows} (hw : S ∪ T ⊆ B) (dis : Disjoint S T)
    (s : S.card = 1) (t : T.card = 3)
    (ok : ∀ i ∈ low B, deg S i = deg T i ∧ 1 ≤ deg T i) : False := by
  have n := card_union_of_disjoint dis
  rw [s,t] at n
  obtain ⟨a,rfl⟩ := card_eq_one.mp s
  obtain ⟨b,c,d,bc,bd,cd,rfl⟩ := card_eq_three.mp t
  rw [singleton_union] at n hw
  apply no_four h size false a b c d hw n
  intro i hi
  obtain ⟨eq,ge⟩ := ok i hi
  have le : deg {a} i ≤ 1 := (card_le_card (sub {a} i)).trans (card_singleton a).le
  have ha : deg {a} i = 1 := by omega
  refine .inr ⟨rfl,?_,?_⟩
  · rwa [← deg_single]
  · rw [← deg_three bc bd cd, ← eq, ha]

theorem no_two_two {B : Rows} (h : Cover B) (size : B.card = 12)
    {S T : Rows} (hw : S ∪ T ⊆ B) (dis : Disjoint S T)
    (s : S.card = 2) (t : T.card = 2)
    (ok : ∀ i ∈ low B, deg S i = deg T i) : False := by
  have n := card_union_of_disjoint dis
  rw [s,t] at n
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp s
  obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp t
  rw [insert_union,singleton_union] at n hw
  apply no_four h size true a b c d hw n
  intro i hi
  refine .inl ⟨rfl,?_⟩
  rw [← deg_two ab, ← deg_two cd]
  exact ok i hi

theorem no_one_one {B : Rows} (h : Cover B) (size : B.card = 12)
    {S T : Rows} (hw : S ∪ T ⊆ B) (dis : Disjoint S T)
    (s : S.card = 1) (t : T.card = 1)
    (ok : ∀ i ∈ low B, deg S i = deg T i) : False := by
  have n := card_union_of_disjoint dis
  rw [s,t] at n
  obtain ⟨a,rfl⟩ := card_eq_one.mp s
  obtain ⟨b,rfl⟩ := card_eq_one.mp t
  have agree (i : P) (hi : i ∈ low B) : bit i a = bit i b := by
    have inj : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
    apply inj
    rw [← deg_single, ← deg_single]
    exact ok i hi
  apply no_alignment h size a (Subset.refl (low B)) hw (.inr ⟨(sizes h size).1,n⟩)
  intro i hi j hj r hr
  rw [orient_mem a (hw hr) i,orient_mem a (hw hr) j]
  change bit i a = bit i r ↔ bit j a = bit j r
  simp only [mem_union,mem_singleton] at hr
  rcases hr with rfl|rfl
  · simp
  · exact iff_of_true (agree i hi) (agree j hj)

end C1484.T13
