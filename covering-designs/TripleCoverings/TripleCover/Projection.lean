module

public import TripleCover.Lower

@[expose] public section

/-! Section 2. Choose three distinct low points in a thirteen-row cover.
All row sets keep their original indices. -/
namespace TripleCover
open Finset

theorem card_three_union {α : Type} [DecidableEq α] (X Y Z : Finset α) :
    (X ∪ Y ∪ Z).card + (X ∩ Y).card + (X ∩ Z).card + (Y ∩ Z).card =
    X.card + Y.card + Z.card + (X ∩ Y ∩ Z).card := by
  have a := card_union_add_card_inter X Y
  have b := card_union_add_card_inter (X ∪ Y) Z
  rw [union_inter_distrib_right] at b
  have c := card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  rw [← inter_inter_distrib_right] at c
  omega

variable {m : ℕ} {B : Rows m 13}

structure Marks (B : Rows m 13) where
  x : Pt m
  y : Pt m
  z : Pt m
  lx : x ∈ low B
  ly : y ∈ low B
  lz : z ∈ low B
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

/-- The three case obligations can be stated separately at each multiplicity. -/
def NoCase (m h : ℕ) : Prop :=
  ∀ B : Rows m 13, IsCover B → ∀ T : Marks B,
    (support B T.x ∩ support B T.y ∩ support B T.z).card ≠ h

namespace Marks
variable (T : Marks B)
def marked : Finset (Pt m) := {T.x, T.y, T.z}
def outside : Finset (Pt m) := univ \ T.marked
def common : Finset (Fin 13) := support B T.x ∩ support B T.y ∩ support B T.z
def visible : Finset (Fin 13) := support B T.x ∪ support B T.y ∪ support B T.z
def residual : Finset (Fin 13) := univ \ T.visible
def projected (u : Pt m) : Finset (Fin 13) := T.visible ∩ support B u

theorem marked_card : T.marked.card = 3 := by
  unfold marked
  rw [card_insert_of_notMem (by simp [T.xy, T.xz]), card_pair T.yz]

theorem outside_card : T.outside.card = 2*m+1-3 := by
  rw [outside, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, T.marked_card]

theorem outside_ne {u : Pt m} (hu : u ∈ T.outside) : T.x ≠ u ∧ T.y ≠ u ∧ T.z ≠ u := by
  simpa [outside, marked, not_or, ne_comm] using hu

theorem common_range (hB : IsCover B) : 1 ≤ T.common.card ∧ T.common.card ≤ 3 := by
  obtain ⟨i, hi⟩ := hB.covers T.x T.y T.z T.xy T.xz T.yz
  constructor
  · exact card_pos.mpr ⟨i, by simp [common, hi]⟩
  · exact (card_le_card inter_subset_left).trans (low_meetings hB T.lx T.xy).le

theorem visible_card (hB : IsCover B) : T.visible.card = 9 + T.common.card := by
  have h := card_three_union (support B T.x) (support B T.y) (support B T.z)
  change T.visible.card + meetings B T.x T.y + meetings B T.x T.z + meetings B T.y T.z =
    degree B T.x + degree B T.y + degree B T.z + T.common.card at h
  rw [low_meetings hB T.lx T.xy, low_meetings hB T.lx T.xz, low_meetings hB T.ly T.yz,
    mem_low.mp T.lx, mem_low.mp T.ly, mem_low.mp T.lz] at h
  omega

theorem residual_card (hB : IsCover B) : T.residual.card = 4 - T.common.card := by
  rw [residual, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    T.visible_card hB]
  omega

/-- An arbitrary support splits into visible and residual incidences. -/
theorem split_rows (S : Finset (Fin 13)) :
    (T.visible ∩ S).card + (T.residual ∩ S).card = S.card := by
  have eq : T.residual ∩ S = S \ T.visible := by ext; simp [residual, and_comm]
  rw [eq, inter_comm, add_comm, card_sdiff_add_card_inter]

theorem projected_bound (hm : 6 ≤ m) (hB : IsCover B) (u : Pt m) :
    2 + T.common.card ≤ (T.projected u).card := by
  have h := T.split_rows (support B u)
  have hr := card_le_card (inter_subset_left :
    T.residual ∩ support B u ⊆ T.residual)
  rw [T.residual_card hB] at hr
  have hd := degree_bound (by omega) hB u
  have hc := (T.common_range hB).2
  unfold degree at hd
  unfold projected
  omega

theorem mark_meetings (hB : IsCover B) {u : Pt m} (hu : u ∈ T.outside) :
    meetings B T.x u = 3 ∧ meetings B T.y u = 3 ∧ meetings B T.z u = 3 := by
  obtain ⟨hx, hy, hz⟩ := T.outside_ne hu
  exact ⟨low_meetings hB T.lx hx, low_meetings hB T.ly hy, low_meetings hB T.lz hz⟩

/-- Every pair of distinct unmarked points meets inside each marked support. -/
theorem compatible (hB : IsCover B) {u v : Pt m}
    (hu : u ∈ T.outside) (hv : v ∈ T.outside) (huv : u ≠ v) :
    ∀ a ∈ T.marked, (support B a ∩ (support B u ∩ support B v)).Nonempty := by
  intro a ha
  obtain ⟨i, hi⟩ := hB.covers a u v (fun e => (mem_sdiff.mp hu).2 (e ▸ ha))
    (fun e => (mem_sdiff.mp hv).2 (e ▸ ha)) huv
  exact ⟨i, by simp [hi]⟩

end Marks
end TripleCover
