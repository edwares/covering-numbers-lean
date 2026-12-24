module

public import LeapsInBounds.Statements.CoveringDesign
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

/-!
Point and pair counts in a purported triple covering by twelve seven-sets.
All rows are blocks of the covering. A support is a set of rows.
-/

@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1484.T13

abbrev P := Fin 13
abbrev Row := Finset P
abbrev Rows := Finset Row
abbrev Cover (B : Rows) := IsCovering 13 7 3 B
def col (B : Rows) (i : P) : Rows := B.filter fun b => i ∈ b
abbrev deg (B : Rows) (i : P) := (col B i).card
abbrev meet (B : Rows) (i j : P) := (col B i ∩ col B j).card
def low (B : Rows) : Row := univ.filter fun i => deg B i = 6
def high (B : Rows) : Row := univ \ low B

theorem sub (B : Rows) (i : P) : col B i ⊆ B := filter_subset _ _

theorem low_iff {B : Rows} {i : P} : i ∈ low B ↔ deg B i = 6 := by
  simp [low]

theorem high_iff {B : Rows} {i : P} : i ∈ high B ↔ deg B i ≠ 6 := by
  simp [high, low_iff]

theorem different {B : Rows} {i j : P} (hi : i ∈ low B) (hj : j ∈ high B) : i ≠ j :=
  fun eq => high_iff.mp hj (eq ▸ low_iff.mp hi)

theorem count (B : Rows) : ∑ i, deg B i = ∑ b ∈ B, b.card := by
  simp_rw [deg, col, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b _
  rw [← sum_filter]
  simp

theorem degree_sum {B : Rows} (h : Cover B) : ∑ i, deg B i = B.card * 7 := by
  rw [count, sum_congr rfl h.1]
  simp

theorem pair_sum {B : Rows} (h : Cover B) (i : P) :
    ∑ j, meet B i j = deg B i * 7 := by
  have eq (j : P) : col B i ∩ col B j = col (col B i) j := by
    ext b
    simp only [col, mem_inter, mem_filter]
    tauto
  have hs : ∀ b ∈ col B i, b.card = 7 := fun b hb => h.1 b (sub B i hb)
  simp only [meet, eq]
  change ∑ j, deg (col B i) j = _
  rw [count, sum_congr rfl hs]
  simp [deg]

theorem triple {B : Rows} (h : Cover B) {i j k : P}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ b ∈ B, i ∈ b ∧ j ∈ b ∧ k ∈ b := by
  have n : ({i,j,k} : Row).card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  obtain ⟨b,hb,hs⟩ := h.2 _ n
  exact ⟨b,hb,by simpa only [insert_subset_iff,singleton_subset_iff] using hs⟩

theorem pair_min {B : Rows} (h : Cover B) {i j : P} (ij : i ≠ j) : 3 ≤ meet B i j := by
  let F := col B i ∩ col B j
  let f := fun b : Row => b \ ({i,j} : Row)
  have all : univ \ ({i,j} : Row) ⊆ F.biUnion f := by
    intro k hk
    have out := (mem_sdiff.mp hk).2
    simp only [mem_insert, mem_singleton, not_or] at out
    obtain ⟨b,hb,hi,hj,hk'⟩ := triple h ij (Ne.symm out.1) (Ne.symm out.2)
    exact mem_biUnion.mpr ⟨b, mem_inter.mpr ⟨mem_filter.mpr ⟨hb,hi⟩,mem_filter.mpr ⟨hb,hj⟩⟩,
      mem_sdiff.mpr ⟨hk',(mem_sdiff.mp hk).2⟩⟩
  have sz : ∀ b ∈ F, (f b).card ≤ 5 := by
    intro b hb
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hb
    have hs : ({i,j} : Row) ⊆ b :=
      insert_subset_iff.mpr ⟨(mem_filter.mp h₁).2, singleton_subset_iff.mpr (mem_filter.mp h₂).2⟩
    dsimp only [f]
    rw [card_sdiff_of_subset hs, h.1 b (sub B i h₁), card_pair ij]
  have bound := (card_le_card all).trans (card_biUnion_le_card_mul F f 5 sz)
  rw [card_sdiff_of_subset (subset_univ _), card_pair ij, card_univ, Fintype.card_fin] at bound
  change 11 ≤ meet B i j * 5 at bound
  omega

theorem off_sum {B : Rows} (h : Cover B) (i : P) :
    ∑ j ∈ univ.erase i, meet B i j = deg B i * 6 := by
  have eq := sum_erase_add univ (meet B i) (mem_univ i)
  rw [pair_sum h, show meet B i i = deg B i by simp [meet,deg]] at eq
  omega

theorem minimum {B : Rows} (h : Cover B) (i : P) : 6 ≤ deg B i := by
  have cmp : ∀ j ∈ univ.erase i, 3 ≤ meet B i j :=
    fun j hj => pair_min h (Ne.symm (mem_erase.mp hj).1)
  have eq := sum_le_sum cmp
  rw [off_sum h, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at eq
  change 36 ≤ deg B i * 6 at eq
  omega

theorem low_pair {B : Rows} (h : Cover B) {i j : P} (hi : i ∈ low B) (ij : i ≠ j) :
    meet B i j = 3 := by
  have cmp : ∀ k ∈ univ.erase i, 3 ≤ meet B i k :=
    fun k hk => pair_min h (Ne.symm (mem_erase.mp hk).1)
  symm
  apply (sum_eq_sum_iff_of_le cmp).mp _ j (mem_erase.mpr ⟨ij.symm,mem_univ _⟩)
  rw [off_sum h, low_iff.mp hi, sum_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]
  rfl

theorem twelve_rows {B : Rows} (h : Cover B) (small : B.card ≤ 12) : B.card = 12 := by
  have t : (∑ _i : P, (6:ℕ)) ≤ ∑ i, deg B i := sum_le_sum fun i _ => minimum h i
  rw [degree_sum h, sum_const, card_univ, Fintype.card_fin] at t
  change 78 ≤ B.card * 7 at t
  omega

theorem high_min {B : Rows} (h : Cover B) {i : P} (hi : i ∈ high B) : 7 ≤ deg B i := by
  have := high_iff.mp hi
  have := minimum h i
  omega

theorem split_sum {B : Rows} (h : Cover B) (size : B.card = 12) :
    (∑ i ∈ high B, deg B i) + (low B).card * 6 = 84 := by
  have s := sum_sdiff (f:=deg B) (subset_univ (low B))
  have eql : ∀ i ∈ low B, deg B i = 6 := fun _ hi => low_iff.mp hi
  rw [degree_sum h, size, sum_congr rfl eql, sum_const] at s
  exact s

theorem split_size (B : Rows) : (high B).card + (low B).card = 13 := by
  unfold high
  rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]

theorem many_low {B : Rows} (h : Cover B) (size : B.card = 12) : 7 ≤ (low B).card := by
  have le : (∑ _i ∈ high B, (7:ℕ)) ≤ ∑ i ∈ high B, deg B i :=
    sum_le_sum fun _ hi => high_min h hi
  rw [sum_const, Nat.nsmul_eq_mul] at le
  have := split_size B
  have := split_sum h size
  omega

/-- Each low point gives a distinct triple of rows avoiding z. -/
theorem high_degree {B : Rows} (h : Cover B) (size : B.card = 12) {z : P}
    (hz : z ∈ high B) : deg B z = 7 := by
  have minZ := high_min h hz
  by_contra bad
  let f := fun i => col B i \ col B z
  let V := B \ col B z
  have countV : V.card ≤ 4 := by
    dsimp only [V]
    rw [card_sdiff_of_subset (sub B z), size]
    change 12 - deg B z ≤ 4
    omega
  have sz : ∀ i ∈ low B, (f i).card = 3 := by
    intro i hi
    have eq := card_sdiff_add_card_inter (col B i) (col B z)
    change (f i).card + meet B i z = deg B i at eq
    rw [low_pair h hi (different hi hz), low_iff.mp hi] at eq
    omega
  have into : Set.MapsTo f ↑(low B) ↑(V.powersetCard 3) := by
    intro i hi
    apply mem_powersetCard.mpr
    refine ⟨?_, sz i hi⟩
    intro b hb
    exact mem_sdiff.mpr ⟨sub B i (mem_sdiff.mp hb).1, (mem_sdiff.mp hb).2⟩
  have inject : Set.InjOn f ↑(low B) := by
    intro i hi j hj same
    by_contra ij
    have inside : f i ⊆ col B i ∩ col B j := by
      intro b hb
      have hb' : b ∈ f j := same ▸ hb
      exact mem_inter.mpr ⟨(mem_sdiff.mp hb).1, (mem_sdiff.mp hb').1⟩
    have eq := eq_of_subset_of_card_le inside (by
      rw [sz i hi]
      exact (low_pair h hi ij).le)
    obtain ⟨b,hb,bi,bj,bz⟩ := triple h ij (different hi hz) (different hj hz)
    have hit : b ∈ col B i ∩ col B j :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨hb,bi⟩,mem_filter.mpr ⟨hb,bj⟩⟩
    rw [← eq] at hit
    exact (mem_sdiff.mp hit).2 (mem_filter.mpr ⟨hb,bz⟩)
  have le := card_le_card_of_injOn f into inject
  rw [card_powersetCard] at le
  have lim : (low B).card ≤ 4 := le.trans (Nat.choose_le_choose 3 countV)
  have := many_low h size
  omega

theorem sizes {B : Rows} (h : Cover B) (size : B.card = 12) :
    (low B).card = 7 ∧ (high B).card = 6 := by
  have total := split_sum h size
  have hi : ∀ i ∈ high B, deg B i = 7 := fun _ hi => high_degree h size hi
  rw [sum_congr rfl hi, sum_const, Nat.nsmul_eq_mul] at total
  have := split_size B
  omega

end C1484.T13
