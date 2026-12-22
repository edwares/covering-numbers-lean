module
public import LeapsInBounds.Proofs.C1794.Project

/-! Necessary conditions for the five-row search. Every point
with a one-element common support, or at least seven disjoint
partners, must lie in both private rows on each side. -/
@[expose] public section
namespace C1794.Five
open Finset
def forced (C : Common) := univ.filter fun i => (support C i).card = 1 ∨ 7 ≤ (miss C i).card
def isolated (C : Common) := univ.filter fun i => miss C i = ∅
def once (C : Common) := univ.filter fun i => (support C i).card = 1
def outside (X : PrivateRows) := univ \ (X 0 ∪ X 1)

variable {C : Common} {X Y : PrivateRows}
theorem symm_miss {i j : Ordinary} (m : j ∈ miss C i) : i ∈ miss C j :=
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.symm⟩

theorem out_size (h : Side C X) : (outside X).card = (X 0 ∩ X 1).card := by
  have eq := card_union_add_card_inter (X 0) (X 1)
  rw [h.size,h.size] at eq
  rw [outside,card_univ_sdiff,Fintype.card_fin]
  omega

theorem out_iso (h : Side C X) : outside X ⊆ isolated C := by
  intro i hi
  have m := (mem_sdiff.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro j hj
  obtain ⟨r,ri,_⟩ := h.edge i j hj
  apply m
  have e : r = 0 ∨ r = 1 := by omega
  rcases e with rfl|rfl
  · exact mem_union_left _ ri
  · exact mem_union_right _ ri

theorem force_side (h : Side C X) (seen : ∀ i, (support C i).Nonempty) :
    forced C ⊆ X 0 ∩ X 1 := by
  intro i hi
  have n : 2 ≤ (support X i).card := by
    rcases (mem_filter.mp hi).2 with one|large
    · have := h.minimum i
      omega
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (miss C i).card by omega)
    obtain ⟨r,ri,_⟩ := h.edge i j hj
    by_contra! small
    have cover : insert i (miss C i) ⊆ X r := by
      apply insert_subset_iff.mpr
      refine ⟨ri,?_⟩
      intro k hk
      obtain ⟨s,si,sk⟩ := h.edge i k hk
      have sr : s = r := card_le_one.mp (show (support X i).card ≤ 1 by omega)
        s (mem_filter.mpr ⟨mem_univ _,si⟩) r (mem_filter.mpr ⟨mem_univ _,ri⟩)
      exact sr ▸ sk
    have off : i ∉ miss C i := by
      intro self
      obtain ⟨s,hs⟩ := seen i
      exact disjoint_left.mp (mem_filter.mp self).2 hs hs
    have le := card_le_card cover
    rw [card_insert_of_notMem off,h.size] at le
    omega
  have all : support X i = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin]; exact n)
  have f (r : Fin 2) : i ∈ X r := (mem_filter.mp (show r ∈ support X i by rw [all]; simp)).2
  exact mem_inter.mpr ⟨f 0,f 1⟩

theorem once_row (h : Side C X) {i : Ordinary} {r : Fin 5} (sing : support C i = {r}) :
    outside X ⊆ C r := by
  intro j hj
  have m : miss C j = ∅ := (mem_filter.mp (out_iso h hj)).2
  by_contra no
  have d : Disjoint (support C i) (support C j) := by
    rw [sing]
    simpa [support] using no
  have e := symm_miss (C:=C) (i:=i) (j:=j) (mem_filter.mpr ⟨mem_univ _,d⟩)
  rw [m] at e
  exact notMem_empty _ e

theorem once_bound (h : Pattern C X Y) : (once C).card ≤ 3 := by
  by_contra! big
  have sub : once C ⊆ X 0 ∩ X 1 := fun _ m =>
    force_side h.left h.seen (mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp m).2⟩)
  have large : 4 ≤ (outside X).card := by
    rw [out_size h.left]
    exact le_trans big (card_le_card sub)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (once C).card by omega)
  obtain ⟨r,hr⟩ := card_eq_one.mp (show (support C i).card = 1 from (mem_filter.mp hi).2)
  have first := once_row h.left hr
  have one : once C ⊆ C r := by
    intro j hj
    obtain ⟨s,hs⟩ := card_eq_one.mp (show (support C j).card = 1 from (mem_filter.mp hj).2)
    have eq : r = s := by
      by_contra ne
      have b := (card_le_card (subset_inter first (once_row h.left hs))).trans (h.overlap r s ne)
      omega
    exact (mem_filter.mp (show r ∈ support C j by rw [hs,eq]; simp)).2
  have dis : Disjoint (once C) (outside X) := by
    apply disjoint_left.mpr
    intro j hj out
    exact (mem_sdiff.mp out).2 (mem_union_left _ (mem_inter.mp (sub hj)).1)
  have b := card_le_card (union_subset one first)
  rw [card_union_of_disjoint dis,h.size] at b
  omega

theorem screen (h : Pattern C X Y) :
    (once C).card ≤ 3 ∧ (forced C).card ≤ 4 ∧ (forced C).card ≤ (isolated C).card ∧
    forced C ⊆ X 0 ∩ X 1 ∧ forced C ⊆ Y 0 ∩ Y 1 := by
  have fx := force_side h.left h.seen
  have fy := force_side h.right h.seen
  have n := card_le_card fx
  refine ⟨once_bound h,n.trans (h.left.overlap 0 1 (by decide)),?_,fx,fy⟩
  rw [← out_size h.left] at n
  exact n.trans (card_le_card (out_iso h.left))

end C1794.Five
