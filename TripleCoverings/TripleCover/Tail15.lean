module

public import TripleCover.Tail

@[expose] public section

/-! A sharper projection argument. For m ≥ 14, the degree count forces
at least eight lows. Fixing one of them leaves at most three projected
triples for all the high points combined. Their overlaps exceed capacity. -/
namespace TripleCover
open Finset

variable {m b : ℕ} {B : Rows m 13}

/-- A high point cannot share three common rows with two low points
once a third low point is available. The same conclusion for a low
point is already supplied by no_three. -/
theorem no_high_match (hB : IsCover B) (hm : 6 ≤ m)
    {x y z v : Pt m} (hx : x ∈ low B) (hy : y ∈ low B) (hz : z ∈ low B)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hv : v ∉ low B)
    (he : support B x ∩ support B y = support B x ∩ support B v) : False := by
  have xv : x ≠ v := fun e => hv (e ▸ hx)
  have yv : y ≠ v := fun e => hv (e ▸ hy)
  have zv : z ≠ v := fun e => hv (e ▸ hz)
  let X := support B x
  let Y := support B y
  let V := support B v
  let Z := support B z
  have hxy : (X ∩ Y).card = 3 := low_meetings hB hx xy
  have hxv : (X ∩ V).card = 3 := low_meetings hB hx xv
  have hyv : (Y ∩ V).card = 3 := low_meetings hB hy yv
  have eq : X ∩ Y = X ∩ V := he
  have sub : X ∩ Y ⊆ V := by rw [eq]; exact inter_subset_right
  have eq' : X ∩ Y = Y ∩ V :=
    eq_of_subset_of_card_le (subset_inter inter_subset_right sub) (hyv.trans hxy.symm).le
  have eq'' : X ∩ Y ∩ V = X ∩ Y := inter_eq_left.mpr sub
  have top : X ∪ Y ∪ V = univ := by
    have h := card_three_union X Y V
    have dx : X.card = 6 := mem_low.mp hx
    have dy : Y.card = 6 := mem_low.mp hy
    have dv : 7 ≤ V.card := by
      have := degree_bound (by omega) hB v
      rw [mem_low] at hv
      change 7 ≤ degree B v
      omega
    rw [eq''] at h
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin]
    omega
  have h := card_three_union (X ∩ Z) (Y ∩ Z) (V ∩ Z)
  rw [← union_inter_distrib_right, ← union_inter_distrib_right,
    ← inter_inter_distrib_right, ← inter_inter_distrib_right,
    ← inter_inter_distrib_right, ← inter_inter_distrib_right,
    top, univ_inter, eq'', ← eq', ← eq] at h
  have hxz : (X ∩ Z).card = 3 := low_meetings hB hx xz
  have hyz : (Y ∩ Z).card = 3 := low_meetings hB hy yz
  have hvz : (V ∩ Z).card = 3 := by rw [inter_comm]; exact low_meetings hB hz zv
  have dz : Z.card = 6 := mem_low.mp hz
  omega

/-- Fix one low point x. The set of all projected triples has size ≤ 10. -/
theorem all_projections (hB : IsCover B) {x : Pt m} (hx : x ∈ low B) :
    ((univ.erase x).image fun y => support B x ∩ support B y).card ≤ 10 := by
  let U : Finset (Pt m) := univ.erase x
  let S := support B x
  let f := fun y => S ∩ support B y
  have all3 : ∀ y ∈ U, (f y).card = 3 :=
    fun _ hy => low_meetings hB hx (mem_erase.mp hy).1.symm
  have hf : ∀ P ∈ U.image f, P ⊆ S ∧ P.card = 3 := by
    intro P hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    exact ⟨inter_subset_left, all3 y hy⟩
  have hi : ∀ P ∈ U.image f, ∀ Q ∈ U.image f, (P ∩ Q).Nonempty := by
    intro P hp Q hq
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
    by_cases he : y = z
    · rw [he, inter_self]
      exact card_pos.mp (by rw [all3 z hz]; decide)
    obtain ⟨i, hi⟩ := hB.covers x y z (mem_erase.mp hy).1.symm (mem_erase.mp hz).1.symm he
    exact ⟨i, by simp [f, S, hi]⟩
  exact ten_triples (mem_low.mp hx) hf hi

def high (B : Rows m 13) : Finset (Pt m) := univ \ low B

theorem low_injection (hm : 6 ≤ m) (hB : IsCover B) {x : Pt m} (hx : x ∈ low B) :
    Set.InjOn (fun y => support B x ∩ support B y) ↑((low B).erase x) := by
  intro y hy z hz he
  by_contra hne
  obtain ⟨hyx, hyl⟩ := mem_erase.mp hy
  obtain ⟨hzx, hzl⟩ := mem_erase.mp hz
  let T : Marks B := ⟨x, y, z, hx, hyl, hzl, hyx.symm, hzx.symm, hne⟩
  apply no_three hm B hB T
  change (support B x ∩ support B y ∩ support B z).card = 3
  change support B x ∩ support B y = support B x ∩ support B z at he
  rw [he, inter_eq_left.mpr (show support B x ∩ support B z ⊆ support B z from inter_subset_right)]
  exact low_meetings hB hx hzx.symm

theorem high_types_bound (hm : 6 ≤ m) (hB : IsCover B) (hl : 3 ≤ (low B).card)
    {x : Pt m} (hx : x ∈ low B) :
    ((high B).image fun y => support B x ∩ support B y).card + (low B).card ≤ 11 := by
  let f := fun y => support B x ∩ support B y
  let L := (low B).erase x
  have disj : Disjoint ((high B).image f) (L.image f) := by
    apply disjoint_left.mpr
    intro P hp hq
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, he⟩ := mem_image.mp hq
    obtain ⟨hyx, hyl⟩ := mem_erase.mp hy
    have lt : ({x, y} : Finset (Pt m)).card < (low B).card := by
      rw [card_pair hyx.symm]
      omega
    obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact no_high_match hB hm hx hyl hz hyx.symm (Ne.symm hn.1) (Ne.symm hn.2) (mem_sdiff.mp hv).2 he
  have sub : (high B).image f ∪ L.image f ⊆ (univ.erase x).image f := by
    apply union_subset
    · apply image_subset_iff.mpr
      intro y hy
      exact mem_image_of_mem f (mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp hy).2 (e.symm ▸ hx), mem_univ _⟩)
    · apply image_subset_iff.mpr
      intro y hy
      exact mem_image_of_mem f (mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ _⟩)
  have hcount := (card_le_card sub).trans (all_projections hB hx)
  rw [card_union_of_disjoint disj, card_image_of_injOn (low_injection hm hB hx),
    card_erase_of_mem hx] at hcount
  change ((high B).image f).card + _ ≤ 11
  omega

/-- Three pairwise intersecting sets without a common point have a triangle
of distinct witnesses, meeting each set at least twice. -/
theorem triangle_rows {F : Finset (Finset (Fin 13))} {S : Finset (Fin 13)}
    (hne : F.Nonempty) (hsize : F.card ≤ 3) (hs : ∀ P ∈ F, P ⊆ S)
    (hpair : ∀ P ∈ F, ∀ Q ∈ F, (P ∩ Q).Nonempty)
    (hmiss : ∀ i ∈ S, ∃ P ∈ F, i ∉ P) :
    F.card = 3 ∧ ∃ R : Finset (Fin 13), R ⊆ S ∧ R.card = 3 ∧
      ∀ P ∈ F, 2 ≤ (R ∩ P).card := by
  obtain ⟨P, hp⟩ := hne
  obtain ⟨a, ha⟩ := hpair P hp P hp
  obtain ⟨Q, hq, hqa⟩ := hmiss a (hs P hp (mem_inter.mp ha).1)
  obtain ⟨i, hi⟩ := hpair P hp Q hq
  obtain ⟨hip, hiq⟩ := mem_inter.mp hi
  obtain ⟨T, ht, hit⟩ := hmiss i (hs P hp hip)
  have pq : P ≠ Q := fun e => hqa (e ▸ (mem_inter.mp ha).1)
  have pt : P ≠ T := fun e => hit (e ▸ hip)
  have qt : Q ≠ T := fun e => hit (e ▸ hiq)
  have hc : ({P,Q,T} : Finset _).card = 3 := card_eq_three.mpr ⟨P,Q,T,pq,pt,qt,rfl⟩
  have exactF : F = {P,Q,T} := (eq_of_subset_of_card_le
    (insert_subset hp (insert_subset hq (singleton_subset_iff.mpr ht))) (hsize.trans hc.ge)).symm
  obtain ⟨j, hj⟩ := hpair P hp T ht
  obtain ⟨k, hk⟩ := hpair Q hq T ht
  obtain ⟨hjp, hjt⟩ := mem_inter.mp hj
  obtain ⟨hkq, hkt⟩ := mem_inter.mp hk
  have ij : i ≠ j := fun e => hit (e.symm ▸ hjt)
  have ik : i ≠ k := fun e => hit (e.symm ▸ hkt)
  have jk : j ≠ k := by
    intro e
    subst k
    obtain ⟨D, hd, hn⟩ := hmiss j (hs P hp hjp)
    rw [exactF, mem_insert, mem_insert, mem_singleton] at hd
    rcases hd with h | h | h <;> subst D <;> contradiction
  refine ⟨exactF ▸ hc, {i,j,k}, insert_subset (hs P hp hip)
    (insert_subset (hs P hp hjp) (singleton_subset_iff.mpr (hs Q hq hkq))),
    card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩, ?_⟩
  intro D hd
  rw [exactF, mem_insert, mem_insert, mem_singleton] at hd
  rcases hd with h | h | h <;> subst D
  · exact one_lt_card.mpr ⟨i, by simp [hip], j, by simp [hjp], ij⟩
  · exact one_lt_card.mpr ⟨i, by simp [hiq], k, by simp [hkq], ik⟩
  · exact one_lt_card.mpr ⟨j, by simp [hjt], k, by simp [hkt], jk⟩

/-- One of the other low points must use one of these three rows.
Otherwise they all induce the same complementary triple. -/
theorem another_low (hm : 6 ≤ m) (hB : IsCover B) (hl : 3 ≤ (low B).card)
    {x : Pt m} (hx : x ∈ low B) {R : Finset (Fin 13)} (hs : R ⊆ support B x)
    (hr : R.card = 3) : ∃ y ∈ (low B).erase x, 1 ≤ (R ∩ support B y).card := by
  have hn : 1 < ((low B).erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp hn
  by_contra! h
  have all_eq : ∀ w ∈ (low B).erase x,
      support B x ∩ support B w = support B x \ R := by
    intro w hw
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hix, hiw⟩ := mem_inter.mp hi
      refine mem_sdiff.mpr ⟨hix, fun hir => ?_⟩
      have hpos := card_pos.mpr (show (R ∩ support B w).Nonempty from
        ⟨i, mem_inter.mpr ⟨hir, hiw⟩⟩)
      have := h w hw
      omega
    · have hsize : (support B x).card = 6 := mem_low.mp hx
      have h3 : (support B x ∩ support B w).card = 3 :=
        low_meetings hB hx (mem_erase.mp hw).1.symm
      rw [card_sdiff_of_subset hs, hsize, hr, h3]
  exact hyz (low_injection hm hB hx hy hz ((all_eq y hy).trans (all_eq z hz).symm))


theorem no_thirteen_from14 (hm : 14 ≤ m) (hB : IsCover B) : False := by
  have h6 : 6 ≤ m := by omega
  have hmin := thirteen_low h6 hB
  have hmax := at_most_eleven_low h6 hB
  have hl : 3 ≤ (low B).card := by omega
  have hhigh : (high B).card = 2*m+1 - (low B).card := by
    rw [high, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (low B).card by omega)
  let f := fun y => support B x ∩ support B y
  let F := (high B).image f
  have ntypes : F.card + (low B).card ≤ 11 := high_types_bound h6 hB hl hx
  have hne : F.Nonempty := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (high B).card by omega)
    exact ⟨f u, mem_image_of_mem f hu⟩
  have xdiff : ∀ u ∈ high B, x ≠ u :=
    fun _ hu e => (mem_sdiff.mp hu).2 (e ▸ hx)
  have sub : ∀ P ∈ F, P ⊆ support B x := by
    intro P hp
    obtain ⟨u, _, rfl⟩ := mem_image.mp hp
    exact inter_subset_left
  have pair : ∀ P ∈ F, ∀ Q ∈ F, (P ∩ Q).Nonempty := by
    intro P hp Q hq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    by_cases he : u = v
    · rw [he, inter_self]
      have h3 : (f v).card = 3 := low_meetings hB hx (xdiff v hv)
      exact card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hB.covers x u v (xdiff u hu) (xdiff v hv) he
    exact ⟨i, by simp [f, hi]⟩
  have miss : ∀ i ∈ support B x, ∃ P ∈ F, i ∉ P := by
    intro i _
    obtain ⟨u, hu, hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (B i).card < (high B).card by rw [hB.size]; omega)
    exact ⟨f u, mem_image_of_mem f hu, fun hi => hn (mem_support.mp (mem_inter.mp hi).2)⟩
  obtain ⟨hF, R, hs, hr, hall⟩ := triangle_rows hne (by omega) sub pair miss
  obtain ⟨y, hy, hsome⟩ := another_low h6 hB hl hx hs hr
  obtain ⟨hyx, hyl⟩ := mem_erase.mp hy
  have high_contrib : ∀ u ∈ high B, 2 ≤ (R ∩ support B u).card := by
    intro u hu
    have he := hall (f u) (mem_image_of_mem f hu)
    unfold f at he
    rwa [← inter_assoc, inter_eq_left.mpr hs] at he
  have lower_sum := sum_le_sum high_contrib
  rw [sum_const, smul_eq_mul] at lower_sum
  let A := insert x (insert y (high B))
  have hya : y ∉ high B := fun h => (mem_sdiff.mp h).2 hyl
  have hxa : x ∉ insert y (high B) := by simp [high, hyx.symm, hx]
  have cap : ∀ i ∈ R, (B i ∩ A).card ≤ m+1 :=
    fun i _ => (card_le_card inter_subset_left).trans (hB.size i).le
  have upper_sum := sum_le_sum cap
  rw [← countOn, sum_const, smul_eq_mul, hr] at upper_sum
  unfold A at upper_sum
  rw [sum_insert hxa, sum_insert hya, inter_eq_left.mpr hs, hr] at upper_sum
  omega

theorem lower14_from14 (hm : 14 ≤ m) (h : Achievable m b) : 14 ≤ b := by
  have h6 : 6 ≤ m := by omega
  have hb : 12 ≤ b := by
    obtain ⟨B, hB⟩ := h
    exact twelve_le h6 hB
  by_contra! lt
  have cases : b = 12 ∨ b = 13 := by omega
  rcases cases with rfl | rfl
  · obtain ⟨B, hB, _⟩ := twelve_forces_four h6 h
    exact no_thirteen_from14 hm hB
  · obtain ⟨B, hB⟩ := h
    exact no_thirteen_from14 hm hB

end TripleCover
