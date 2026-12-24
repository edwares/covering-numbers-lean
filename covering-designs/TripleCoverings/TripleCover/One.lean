module

public import TripleCover.OneFreq

@[expose] public section

/-! The unique surviving orbit for one common row. The six repeated
types have five visible meetings each. Every copy therefore needs at
least two residual rows. Summing omissions gives a contradiction. -/
namespace TripleCover
open Finset

namespace One

variable {m g : ℕ} {B : Rows m 13} {T : Marks B} {p : Pt m → ℕ}

/-- Points belonging to one of the six repeated types. -/
def repeated (T : Marks B) (p : Pt m → ℕ) : Finset (Pt m) :=
  T.outside.filter fun u => p u ∈ six

theorem repeated_count (hg : ∀ i ∈ six, freq T.outside p i = g) (i : ℕ) :
    freq (repeated T p) p i = if i ∈ six then g else 0 := by
  have h : ((repeated T p).filter fun u => p u = i) =
      if i ∈ six then (T.outside.filter fun u => p u = i) else ∅ := by
    ext u
    by_cases he : p u = i <;> by_cases hi : i ∈ six <;>
      simp [repeated, he, hi]
  unfold freq
  rw [h]
  by_cases hi : i ∈ six
  · simpa [hi] using (show (T.outside.filter fun u => p u = i).card = g from hg i hi)
  · simp [hi]

theorem repeated_total (hg : ∀ i ∈ six, freq T.outside p i = g) :
    (repeated T p).card = 6*g := by
  rw [total6_count (X := repeated T p) (p := p) (fun _ hu => (mem_filter.mp hu).2)]
  simp only [total6, repeated_count hg]
  simp [six]
  omega

theorem misses (hB : IsCover B) (hmg : m = 3*g+2) (hg : ∀ i ∈ six, freq T.outside p i = g)
    (i : Fin 13) :
    3*g ≤ total6 (freq (repeated T p \ B i) p) + 3 := by
  have h := card_sdiff_add_card_inter (repeated T p) (B i)
  have le := card_le_card (inter_subset_right : repeated T p ∩ B i ⊆ B i)
  rw [hB.size] at le
  rw [repeated_total hg, total6_count (X := repeated T p \ B i) (p := p)
    (fun _ hu => (mem_filter.mp (mem_sdiff.mp hu).1).2)] at h
  omega

theorem five_visible (i : ℕ) (hi : i ∈ six) :
    (univ.filter fun j : Fin 13 => i.testBit j.val).card = 5 := by
  simp only [six, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem omitted_once (hm : 6 ≤ m) (hB : IsCover B) (hc : T.common.card = 1)
    (g2 : 2 ≤ g) (hg : ∀ i ∈ six, freq T.outside p i = g)
    (size : ∀ u ∈ T.outside, (T.projected u).card =
      (univ.filter fun i : Fin 13 => (p u).testBit i.val).card)
    (same : ∀ u ∈ T.outside, ∀ v ∈ T.outside, p u = p v → T.projected u = T.projected v)
    {u : Pt m} (hu : u ∈ repeated T p) :
    (T.residual \ support B u).card ≤ 1 := by
  obtain ⟨hou, htu⟩ := mem_filter.mp hu
  have h5 : (T.projected u).card = 5 := (size u hou).trans (five_visible _ htu)
  have many : 1 < (T.outside.filter fun v => p v = p u).card :=
    g2.trans (hg _ htu).ge
  obtain ⟨v, hv, hne⟩ : ∃ v ∈ T.outside.filter (fun v => p v = p u), u ≠ v := by
    by_contra! h
    exact (Nat.not_le.mpr many) (card_le_one.mpr fun x hx y hy => (h x hx).symm.trans (h y hy))
  obtain ⟨hov, hvu⟩ := mem_filter.mp hv
  have notlow : u ∉ low B := by
    intro hl
    have hsub : T.projected u ⊆ support B u ∩ support B v := by
      apply subset_inter inter_subset_right
      change T.projected u ⊆ support B v
      rw [same u hou v hov hvu.symm]
      exact inter_subset_right
    have hle := (card_le_card hsub).trans (low_meetings hB hl hne).le
    omega
  have hr := T.residual_card hB
  have hd := degree_bound (by omega) hB u
  rw [mem_low] at notlow
  have hs := T.split_rows (support B u)
  change (T.projected u).card + _ = degree B u at hs
  have eq := card_sdiff_add_card_inter T.residual (support B u)
  omega

theorem disjoint_omissions
    (once : ∀ u ∈ repeated T p, (T.residual \ support B u).card ≤ 1)
    {i j : Fin 13} (hi : i ∈ T.residual) (hj : j ∈ T.residual) (hij : i ≠ j) :
    Disjoint (repeated T p \ B i) (repeated T p \ B j) := by
  refine disjoint_left.mpr ?_
  intro u hu hv
  apply hij
  apply card_le_one.mp (once u (mem_sdiff.mp hu).1)
  · exact mem_sdiff.mpr ⟨hi, fun h => (mem_sdiff.mp hu).2 (mem_support.mp h)⟩
  · exact mem_sdiff.mpr ⟨hj, fun h => (mem_sdiff.mp hv).2 (mem_support.mp h)⟩

theorem freq_union {A D : Finset (Pt m)} (h : Disjoint A D) (i : ℕ) :
    freq (A ∪ D) p i = freq A p i + freq D p i := by
  unfold freq
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

theorem column_bound (hg : ∀ i ∈ six, freq T.outside p i = g)
    {r s t : Fin 13}
    (hrs : Disjoint (repeated T p \ B r) (repeated T p \ B s))
    (hrt : Disjoint (repeated T p \ B r) (repeated T p \ B t))
    (hst : Disjoint (repeated T p \ B s) (repeated T p \ B t)) (i : ℕ) :
    freq (repeated T p \ B r) p i + freq (repeated T p \ B s) p i +
      freq (repeated T p \ B t) p i ≤ g := by
  rw [← freq_union hrs, ← freq_union (disjoint_union_left.mpr ⟨hrt, hst⟩)]
  apply le_trans _ (show freq (repeated T p) p i ≤ g by
    rw [repeated_count hg]
    split <;> omega)
  apply card_le_card
  apply filter_subset_filter
  exact union_subset (union_subset sdiff_subset sdiff_subset) sdiff_subset

theorem omission_witness {r : Fin 13} {i : ℕ}
    (h : 0 < freq (repeated T p \ B r) p i) :
    ∃ u ∈ T.outside, p u = i ∧ u ∉ B r := by
  obtain ⟨u, hu⟩ := card_pos.mp h
  obtain ⟨hur, hi⟩ := mem_filter.mp hu
  obtain ⟨hu', hn⟩ := mem_sdiff.mp hur
  exact ⟨u, (mem_filter.mp hu').1, hi, hn⟩

end One

open TripleCover.One in
/-- No covering can have the eight surviving normalized visible types
for a triple of low points with one common row. -/
theorem one_impossible {m : ℕ} {B : Rows m 13} (T : Marks B) (hm : 6 ≤ m)
    (hB : IsCover B) (hc : T.common.card = 1) (p : Pt m → ℕ)
    (hp : ∀ u ∈ T.outside, p u ∈ ([206,316,481,626,665,775,938,980] : List ℕ))
    (mass : ∀ i : ℕ, i < 10 → (T.outside.filter fun u => (p u).testBit i).card +
      (if i < 1 then 3 else if i < 7 then 2 else 1) = m + 1)
    (size : ∀ u ∈ T.outside, (T.projected u).card =
      (univ.filter fun i : Fin 13 => (p u).testBit i.val).card)
    (meet : ∀ u ∈ T.outside, ∀ v ∈ T.outside, ∀ w ∈ T.outside, ∀ i ∈ T.visible,
      u ∈ B i → v ∈ B i → w ∈ B i → p u &&& p v &&& p w ≠ 0)
    (same : ∀ u ∈ T.outside, ∀ v ∈ T.outside, p u = p v → T.projected u = T.projected v) :
    False := by
  obtain ⟨g, g2, hmg, hg⟩ := regular hm hp mass
  have hr : T.residual.card = 3 := by rw [T.residual_card hB, hc]
  obtain ⟨r, s, t, rs, rt, st, hrs⟩ := card_eq_three.mp hr
  have a : r ∈ T.residual := by simp [hrs]
  have b : s ∈ T.residual := by simp [hrs]
  have c : t ∈ T.residual := by simp [hrs]
  have once : ∀ u ∈ repeated T p, (T.residual \ support B u).card ≤ 1 :=
    fun _ hu => omitted_once hm hB hc g2 hg size same hu
  have bound := column_bound hg (disjoint_omissions once a b rs)
    (disjoint_omissions once a c rt) (disjoint_omissions once b c st)
  refine count_contradiction g2 _ _ _ (misses hB hmg hg r) (misses hB hmg hg s)
    (misses hB hmg hg t) bound ?_
  intro i j k empty ij ik jk hi hj hk
  obtain ⟨u, hu, hui, hur⟩ := omission_witness hi
  obtain ⟨v, hv, hvj, hvs⟩ := omission_witness hj
  obtain ⟨w, hw, hwk, hwt⟩ := omission_witness hk
  obtain ⟨l, hul, hvl, hwl⟩ := hB.covers u v w
    (fun e => ij (hui.symm.trans ((congrArg p e).trans hvj)))
    (fun e => ik (hui.symm.trans ((congrArg p e).trans hwk)))
    (fun e => jk (hvj.symm.trans ((congrArg p e).trans hwk)))
  have hl : l ∈ T.visible := by
    by_contra hn
    have hmem : l ∈ T.residual := mem_sdiff.mpr ⟨mem_univ _, hn⟩
    rw [hrs, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with e | e | e
    · exact hur (e ▸ hul)
    · exact hvs (e ▸ hvl)
    · exact hwt (e ▸ hwl)
  exact meet u hu v hv w hw l hl hul hvl hwl (by rw [hui, hvj, hwk, empty])

end TripleCover
