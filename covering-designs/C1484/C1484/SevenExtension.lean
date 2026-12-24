module

public import C1484.SevenEndpoints

/-!
# One-sided extensions of the six common rows

After erasing the marked endpoints the six common rows have width six.
An extension contributes seven rows of width seven. Together the two
groups cover every triple. We count indexed row occurrences throughout.
-/
@[expose] public section
open Finset
namespace C1484.Seven

abbrev Side := Point → Finset (Fin 7)

variable {n : ℕ}

/-- The points of one row in the column representation. -/
def traceRow (A : Point → Finset (Fin n)) (r : Fin n) :=
  univ.filter fun i => r ∈ A i

@[simp] theorem in_traceRow {A : Point → Finset (Fin n)} {r : Fin n} {i : Point} :
    i ∈ traceRow A r ↔ r ∈ A i := by simp [traceRow]

def hits (A : Point → Finset (Fin n)) (q : Finset Point) : Prop :=
  ∃ r, q ⊆ traceRow A r

instance (A : Point → Finset (Fin n)) (q : Finset Point) : Decidable (hits A q) := by
  unfold hits
  infer_instance

/-- A relaxation allowing repeated rows. Both sides of an actual
endpoint family will satisfy these conditions on the very same A. -/
def Extension (A : Array6) (X : Side) : Prop :=
  (∀ r, (traceRow X r).card = 7) ∧
  ∀ q : Finset Point, q.card = 3 → hits A q ∨ hits X q

def meetings (A : Array6) (X : Side) (i j : Point) : ℕ :=
  (A i ∩ A j).card + (X i ∩ X j).card

/-- Third points supplied in rows through a pair. -/
def partners (A : Point → Finset (Fin n)) (i j : Point) :=
  (A i ∩ A j).biUnion fun r => traceRow A r \ {i,j}

private theorem partners_bound {A : Point → Finset (Fin n)} {w : ℕ}
    (size : ∀ r, (traceRow A r).card = w) {i j : Point} (ne : i ≠ j) :
    (partners A i j).card ≤ (A i ∩ A j).card * (w-2) := by
  apply card_biUnion_le_card_mul
  intro r hr
  have sub : ({i,j} : Finset Point) ⊆ traceRow A r := by
    simp only [insert_subset_iff,singleton_subset_iff,in_traceRow]
    exact mem_inter.mp hr
  rw [card_sdiff_of_subset sub, size, card_pair ne]

private theorem mem_partners {A : Point → Finset (Fin n)} {i j k : Point}
    (hk : k ∉ ({i,j} : Finset Point)) (h : hits A {k,i,j}) : k ∈ partners A i j := by
  obtain ⟨r,sub⟩ := h
  simp only [insert_subset_iff,singleton_subset_iff,in_traceRow] at sub
  exact mem_biUnion.mpr ⟨r,mem_inter.mpr sub.2,mem_sdiff.mpr ⟨in_traceRow.mpr sub.1,hk⟩⟩

variable {A : Array6} {X : Side}

/-- Each pair has ten partners to cover. One common row meets both
points, hence two rows would provide at most four plus five partners. -/
theorem meetings_min (a : Common A) (h : Extension A X) {i j : Point} (ne : i ≠ j) :
    3 ≤ meetings A X i j := by
  have sub : univ \ ({i,j} : Finset Point) ⊆ partners A i j ∪ partners X i j := by
    intro k hk
    have out := (mem_sdiff.mp hk).2
    have sz : ({k,i,j} : Finset Point).card = 3 := by
      rw [card_insert_of_notMem out,card_pair ne]
    exact mem_union.mpr ((h.2 _ sz).imp (mem_partners out) (mem_partners out))
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (subset_univ _),card_pair ne,card_univ,Fintype.card_fin] at count
  have ca : ∀ r, (traceRow A r).card = 6 := a.2.1
  have c := partners_bound ca ne
  have d := partners_bound h.1 ne
  obtain ⟨r,ri,rj⟩ := a.2.2 i j
  have pos : 0 < (A i ∩ A j).card := card_pos.mpr ⟨r,mem_inter.mpr ⟨ri,rj⟩⟩
  unfold meetings
  omega

private theorem partner_sum {B : Point → Finset (Fin n)} {w : ℕ}
    (size : ∀ r, (traceRow B r).card = w) (i : Point) :
    ∑ j ∈ univ.erase i, (B i ∩ B j).card = (B i).card * (w-1) := by
  have row (j : Point) : B i ∩ B j = (B i).filter (fun r => r ∈ B j) := by
    ext; simp
  simp only [row, card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  have calc_row (r) (hr : r ∈ B i) : (∑ j ∈ univ.erase i, if r ∈ B j then 1 else 0) = w-1 := by
    rw [← sum_filter, ← card_eq_sum_ones]
    rw [show (univ.erase i).filter (fun j => r ∈ B j) = (traceRow B r).erase i by
      ext; simp]
    rw [card_erase_of_mem (in_traceRow.mpr hr),size]
  rw [sum_congr rfl calc_row,sum_const,smul_eq_mul, ← card_eq_sum_ones]

theorem meetings_sum (a : Common A) (h : Extension A X) (i : Point) :
    ∑ j ∈ univ.erase i, meetings A X i j = 15 + (X i).card * 6 := by
  have ca : ∀ r, (traceRow A r).card = 6 := a.2.1
  unfold meetings
  rw [sum_add_distrib, partner_sum ca, partner_sum h.1, a.1]

theorem extension_degree (a : Common A) (h : Extension A X) (i : Point) :
    3 ≤ (X i).card := by
  have cmp := sum_le_sum (s := univ.erase i) (f:=fun _ => 3) (g:=meetings A X i)
    (fun j hj => meetings_min a h (mem_erase.mp hj).1.symm)
  rw [meetings_sum a h,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,smul_eq_mul] at cmp
  omega

theorem extension_tight (a : Common A) (h : Extension A X) {i : Point}
    (tight : (X i).card = 3) {j : Point} (ne : i ≠ j) :
    meetings A X i j = 3 := by
  have cmp : ∀ j ∈ univ.erase i, 3 ≤ meetings A X i j :=
    fun _ hj => meetings_min a h (mem_erase.mp hj).1.symm
  symm
  apply (sum_eq_sum_iff_of_le cmp).mp _ j (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)
  rw [meetings_sum a h,tight,sum_const,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]
  rfl

end C1484.Seven
