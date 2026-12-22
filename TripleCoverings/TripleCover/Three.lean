module

public import TripleCover.Projection

@[expose] public section

/-! Section 3. Three common rows are impossible. No finite enumeration is used. -/
namespace TripleCover
open Finset
variable {m : ℕ} {B : Rows m 13}

namespace Marks
variable (T : Marks B)

/-- In the case h=3 every pair of marks has exactly the same common rows. -/
theorem pair_rows (hB : IsCover B) (hc : T.common.card = 3) :
    support B T.x ∩ support B T.y = T.common ∧
    support B T.x ∩ support B T.z = T.common ∧
    support B T.y ∩ support B T.z = T.common := by
  have help (u v : Pt m) (he : meetings B u v = 3)
      (hs : T.common ⊆ support B u ∩ support B v) :
      support B u ∩ support B v = T.common :=
    (eq_of_subset_of_card_le hs (he.trans hc.symm).le).symm
  refine ⟨help _ _ (low_meetings hB T.lx T.xy) inter_subset_left,
    help _ _ (low_meetings hB T.lx T.xz) ?_, help _ _ (low_meetings hB T.ly T.yz) ?_⟩
  · exact inter_subset_inter_right inter_subset_left
  · exact inter_subset_inter_right inter_subset_right

/-- Inclusion-exclusion on any chosen slice of rows S. -/
theorem slice (hB : IsCover B) (hc : T.common.card = 3) (S : Finset (Fin 13)) :
    (T.visible ∩ S).card + 2 * (T.common ∩ S).card =
    (support B T.x ∩ S).card + (support B T.y ∩ S).card + (support B T.z ∩ S).card := by
  obtain ⟨hxy, hxz, hyz⟩ := T.pair_rows hB hc
  have eq := card_three_union (support B T.x ∩ S) (support B T.y ∩ S) (support B T.z ∩ S)
  rw [← union_inter_distrib_right, ← union_inter_distrib_right,
    ← inter_inter_distrib_right, ← inter_inter_distrib_right, ← inter_inter_distrib_right,
    ← inter_inter_distrib_right] at eq
  change (T.visible ∩ S).card + _ + _ + _ = _ + (T.common ∩ S).card at eq
  rw [hxy, hxz, hyz] at eq
  omega

/-- How many common rows contain u? -/
def hits (u : Pt m) : ℕ := (T.common ∩ support B u).card

theorem hits_pos (hB : IsCover B) (hc : T.common.card = 3)
    {u : Pt m} (hu : u ∈ T.outside) : 1 ≤ T.hits u := by
  obtain ⟨hx, hy, _⟩ := T.outside_ne hu
  obtain ⟨i, hi⟩ := hB.covers T.x T.y u T.xy hx hy
  rw [hits, ← (T.pair_rows hB hc).1]
  exact card_pos.mpr ⟨i, by simp [hi]⟩

theorem hit_classification (hm : 6 ≤ m) (hB : IsCover B) (hc : T.common.card = 3)
    {u : Pt m} (hu : u ∈ T.outside) :
    T.hits u = 1 ∨ (T.hits u = 2 ∧ u ∈ low B ∧ T.residual ⊆ support B u) := by
  have eq := T.slice hB hc (support B u)
  change (T.projected u).card + 2 * T.hits u =
    meetings B T.x u + meetings B T.y u + meetings B T.z u at eq
  obtain ⟨hx, hy, hz⟩ := T.mark_meetings hB hu
  rw [hx, hy, hz] at eq
  have hp := T.projected_bound hm hB u
  have hpos := T.hits_pos hB hc hu
  by_cases h1 : T.hits u = 1
  · exact .inl h1
  have htot := T.split_rows (support B u)
  change (T.projected u).card + (T.residual ∩ support B u).card = degree B u at htot
  have hr := T.residual_card hB
  have hle := card_le_card (inter_subset_left : T.residual ∩ support B u ⊆ T.residual)
  have hd := degree_bound (by omega) hB u
  refine .inr ⟨by omega, mem_low.mpr (by omega), ?_⟩
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))

def doubles : Finset (Pt m) := T.outside.filter fun u => T.hits u = 2

theorem doubles_card (hm : 6 ≤ m) (hB : IsCover B) (hc : T.common.card = 3) :
    T.doubles.card = m - 4 := by
  have inc : ∀ i ∈ T.common, T.marked ⊆ B i := by
    intro i hi
    simp only [common, mem_inter, mem_support] at hi
    exact insert_subset hi.1.1 (insert_subset hi.1.2 (singleton_subset_iff.mpr hi.2))
  have eq := countOutside hB inc
  change (∑ u ∈ T.outside, T.hits u) = _ at eq
  have cls : ∀ u ∈ T.outside, T.hits u = 1 + (if T.hits u = 2 then 1 else 0) := by
    intro u hu
    have := T.hit_classification hm hB hc hu
    split <;> omega
  rw [sum_congr rfl cls, sum_add_distrib, sum_const, smul_eq_mul, ← card_filter,
    T.outside_card, hc, T.marked_card] at eq
  unfold doubles
  omega

/-- A low double and a single in the residual row must meet in a common row. -/
theorem share_common (hB : IsCover B) (hc : T.common.card = 3)
    {i : Fin 13} (hi : i ∈ T.residual) {u v : Pt m}
    (hu : u ∈ T.outside) (hv : v ∈ T.outside) (huv : u ≠ v)
    (hui : u ∈ B i) (hvi : v ∈ B i) (hl : v ∈ low B) :
    (T.common ∩ (support B u ∩ support B v)).Nonempty := by
  let S := support B u ∩ support B v
  have meet := T.compatible hB hu hv huv
  have hx := card_pos.mpr (meet T.x (by simp [marked]))
  have hy := card_pos.mpr (meet T.y (by simp [marked]))
  have hz := card_pos.mpr (meet T.z (by simp [marked]))
  have hres : 0 < (T.residual ∩ S).card :=
    card_pos.mpr ⟨i, mem_inter.mpr ⟨hi, by simp [S, hui, hvi]⟩⟩
  have hsize : S.card = 3 := by
    unfold S
    rw [inter_comm]
    exact low_meetings hB hl huv.symm
  have eq := T.slice hB hc S
  have tot := T.split_rows S
  change 0 < (support B T.x ∩ S).card at hx
  change 0 < (support B T.y ∩ S).card at hy
  change 0 < (support B T.z ∩ S).card at hz
  change (T.common ∩ S).Nonempty
  apply card_pos.mp
  omega

/-- There are five singles in the residual row. They cannot all fit
into the two common rows selected by any fixed double. -/
theorem impossible_three (hm : 6 ≤ m) (hB : IsCover B) (hc : T.common.card = 3) :
    False := by
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < T.residual.card by rw [T.residual_card hB, hc]; decide)
  have hd := T.doubles_card hm hB hc
  have double_info : ∀ v ∈ T.doubles, v ∈ T.outside ∧ v ∈ low B ∧ v ∈ B r := by
    intro v hv
    obtain ⟨ho, he⟩ := mem_filter.mp hv
    have ht := T.hit_classification hm hB hc ho
    obtain ⟨_, hl, hs⟩ := ht.resolve_left (by omega)
    exact ⟨ho, hl, mem_support.mp (hs hr)⟩
  have hsub : T.doubles ⊆ B r := fun v hv => (double_info v hv).2.2
  let A := B r \ T.doubles
  have ha : A.card = 5 := by
    rw [show A = _ from rfl, card_sdiff_of_subset hsub, hB.size, hd]
    omega
  have singles : ∀ u ∈ A, u ∈ T.outside ∧ T.hits u = 1 := by
    intro u hu
    obtain ⟨hur, hnd⟩ := mem_sdiff.mp hu
    have ho : u ∈ T.outside := by
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hmark
      apply (mem_sdiff.mp hr).2
      simp only [marked, mem_insert, mem_singleton] at hmark
      rcases hmark with h | h | h <;> subst u <;> simp [visible, hur]
    refine ⟨ho, (T.hit_classification hm hB hc ho).resolve_right ?_⟩
    exact fun h => hnd (mem_filter.mpr ⟨ho, h.1⟩)
  have share : ∀ u ∈ A, ∀ v ∈ T.doubles, (T.common ∩ (support B u ∩ support B v)).Nonempty := by
    intro u hu v hv
    obtain ⟨hvo, hvl, hvr⟩ := double_info v hv
    obtain ⟨hur, hnd⟩ := mem_sdiff.mp hu
    exact T.share_common hB hc hr (singles u hu).1 hvo
      (fun he => hnd (he.symm ▸ hv)) hur hvr hvl
  have cap : ∀ j ∈ T.common, (B j ∩ A).card ≤ 2 := by
    intro j hj
    by_cases hne : (B j ∩ A).Nonempty
    · obtain ⟨u, hu⟩ := hne
      obtain ⟨huj, hua⟩ := mem_inter.mp hu
      have hmark : T.marked ⊆ B j := by
        simp only [common, mem_inter, mem_support] at hj
        exact insert_subset hj.1.1 (insert_subset hj.1.2 (singleton_subset_iff.mpr hj.2))
      have allD : T.doubles ⊆ B j \ T.marked := by
        intro v hv
        obtain ⟨k, hk⟩ := share u hua v hv
        rw [← inter_assoc] at hk
        obtain ⟨hku, hkv⟩ := mem_inter.mp hk
        have hjs : j ∈ T.common ∩ support B u := mem_inter.mpr ⟨hj, mem_support.mpr huj⟩
        have he : k = j := card_le_one.mp (singles u hua).2.le k hku j hjs
        exact mem_sdiff.mpr ⟨mem_support.mp (he ▸ hkv),
          (mem_sdiff.mp (double_info v hv).1).2⟩
      have hsmall : B j ∩ A ⊆ (B j \ T.marked) \ T.doubles := by
        intro w hw
        obtain ⟨hwj, hwa⟩ := mem_inter.mp hw
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwj, (mem_sdiff.mp (singles w hwa).1).2⟩,
          (mem_sdiff.mp hwa).2⟩
      have hs := card_le_card hsmall
      rw [card_sdiff_of_subset allD, card_sdiff_of_subset hmark, hB.size, T.marked_card] at hs
      omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      decide
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.doubles.card by omega)
  let R := T.common ∩ support B v
  have hR : R.card = 2 := (mem_filter.mp hv).2
  have hsmall : ∀ j ∈ R, (B j ∩ A).card ≤ 2 :=
    fun j hj => cap j (mem_inter.mp hj).1
  have hlarge : ∀ u ∈ A, 1 ≤ (R ∩ support B u).card := by
    intro u hu
    unfold R
    rw [inter_right_comm, inter_assoc]
    exact card_pos.mpr (share u hu v hv)
  have contradiction := (sum_le_sum hlarge).trans ((countOn B R A).le.trans (sum_le_sum hsmall))
  rw [sum_const, sum_const, ha, hR, smul_eq_mul, smul_eq_mul] at contradiction
  omega

end Marks

theorem no_three (hm : 6 ≤ m) : NoCase m 3 :=
  fun _ hB T => T.impossible_three hm hB

/-- Only the two multiplicities handled by the finite reduction remain. -/
theorem fewLow_of_cases (hm : 6 ≤ m) (h1 : NoCase m 1) (h2 : NoCase m 2) : FewLow m := by
  intro B hB
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp h
  let T : Marks B := ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩
  have ne1 : T.common.card ≠ 1 := h1 B hB T
  have ne2 : T.common.card ≠ 2 := h2 B hB T
  have ne3 : T.common.card ≠ 3 := no_three hm B hB T
  have := T.common_range hB
  omega

theorem lower_of_cases {b : ℕ} (hm : 6 ≤ m) (h1 : NoCase m 1) (h2 : NoCase m 2)
    (h : Achievable m b) : (if m ≤ 8 then 13 else 14) ≤ b :=
  lower hm (fewLow_of_cases hm h1 h2) h

end TripleCover
