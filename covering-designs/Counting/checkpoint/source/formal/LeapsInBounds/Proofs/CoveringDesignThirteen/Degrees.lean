module
public import LeapsInBounds.Proofs.CoveringDesignThirteen.Bits

/-!
# Pinning two points of degree seven

At least seven points have degree six. Off the blocks of a high point,
each minimum point occupies a distinct triple, so at least five blocks
miss the high point. Thus every high point has degree seven. A congruence
then forces a pair of high points in three, five or six common blocks.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignThirteen
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignLinks CoveringDesignStars
abbrev V := Fin 13
abbrev Block := Finset V
abbrev Family := Finset Block
variable {B : Family}

structure Tight (B : Family) : Prop where
  cov : IsCovering 13 7 3 B
  size : B.card = 12
  low : ∀ x, 6 ≤ deg B x
  count : 7 ≤ (minima B).card
  pair : Pairs B 3
  exactPair : ∀ x ∈ minima B, ∀ y, y ≠ x → mult B x y = 3

theorem tight (hc : IsCovering 13 7 3 B) (small : B.card ≤ 12) : Tight B := by
  have hp := pairs_three (p := 3) hc (by decide)
  have lo := point_min (r := 6) hc hp (by decide)
  have sz := size_from_degree hc lo (by decide) small
  have := many hc lo
  refine ⟨hc,sz,lo,by omega,hp,?_⟩
  intro x hx y ny
  have := pair_max hc hp ny
  rw [is_min.mp hx] at this
  exact le_antisymm (by omega) (hp _ _ ny)

variable (h : Tight B)
include h
theorem upper (y : V) : deg B y ≤ 7 := by
  by_contra! high
  let off := B \ rows B y
  let g := fun x => off ∩ rows B x
  have ny (x) (hx : x ∈ minima B) : y ≠ x := by
    rintro rfl; rw [is_min.mp hx] at high; omega
  have eq (x) (hx : x ∈ minima B) : (g x).card = 3 := by
    rw [show g x = rows B x \ rows B y by ext; simp [g,off]; tauto,
      card_sdiff,inter_comm,intersection]
    change deg B x - mult B x y = 3
    rw [h.exactPair x hx y (ny x hx),is_min.mp hx]
  have inj : Set.InjOn g (minima B) := by
    intro x hx z hz same
    by_contra ne
    have sub : g x ⊆ rows B x ∩ rows B z := by
      intro a ha
      exact mem_inter.mpr ⟨(mem_inter.mp ha).2,(mem_inter.mp (same ▸ ha : a ∈ g z)).2⟩
    have full := eq_of_subset_of_card_le sub (by
      rw [eq x hx,intersection]; exact (h.exactPair x hx z (Ne.symm ne)).le)
    obtain ⟨a,ha⟩ := card_pos.mp (triple h.cov (Ne.symm ne)
      (mem_erase.mpr ⟨ny z hz,mem_erase.mpr ⟨ny x hx,mem_univ _⟩⟩))
    obtain ⟨ha,hy⟩ := mem_rows.mp ha
    rw [← intersection,← full] at ha
    obtain ⟨hb,no⟩ := mem_sdiff.mp (mem_inter.mp ha).1
    exact no (mem_rows.mpr ⟨hb,hy⟩)
  have sub : (minima B).image g ⊆ off.powersetCard 3 := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_powersetCard.mpr ⟨inter_subset_left,eq x hx⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn inj, card_powersetCard] at bound
  have sm : off.card ≤ 4 := by
    unfold off
    rw [card_sdiff_of_subset (show rows B y ⊆ B from filter_subset _ _),h.size]
    change 12 - deg B y ≤ 4
    omega
  have := bound.trans (Nat.choose_le_choose 3 sm)
  exact (by decide : ¬ 7 ≤ Nat.choose 4 3) (h.count.trans this)

theorem exact_min : (minima B).card = 7 := by
  have eq (x : V) (_ : x ∈ univ) : deg B x + (if x ∈ minima B then 1 else 0) = 7 := by
    have := upper h x
    have := h.low x
    simp only [is_min]
    split <;> omega
  have := sum_congr rfl eq
  rw [sum_add_distrib,total h.cov,h.size,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at this
  omega

theorem high_pair : ∃ y z, y ≠ z ∧ deg B y = 7 ∧ deg B z = 7 ∧
    (mult B y z = 3 ∨ mult B y z = 5 ∨ mult B y z = 6) := by
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card (show (minima B).card < univ.card by
    rw [exact_min h,card_univ,Fintype.card_fin]; decide)
  have seven (x) (hx : x ∉ minima B) : deg B x = 7 := by
    have := upper h x
    have := h.low x
    rw [is_min] at hx
    omega
  by_contra! no
  have eq (z) (hz : z ∈ univ.erase y) :
      mult B y z + (if z ∈ minima B then 1 else 0) =
      4 + 3*(if mult B y z = 7 then 1 else 0) := by
    have ne := (mem_erase.mp hz).1
    split
    · rename_i hm
      rw [CoveringDesignCounts.symm B y z,h.exactPair _ hm _ ne.symm]; decide
    · rename_i hm
      have := no y z ne.symm (seven y hy) (seven z hm)
      have := h.pair y z ne
      have cap : mult B y z ≤ 7 :=
        (card_le_card (filter_subset _ _)).trans_eq (seven y hy)
      split <;> omega
  have sub : minima B ⊆ univ.erase y := by
    intro z hz
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
  have tt := sum_congr rfl eq
  rw [sum_add_distrib,sum_add_distrib,others h.cov,seven y hy,← card_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub,exact_min h,sum_const,Nat.nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,← mul_sum] at tt
  omega

end LeapsInBounds.Proofs.CoveringDesignThirteen
