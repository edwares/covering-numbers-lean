module
public import C1484.SevenExtract

/-!
# Permuting rows and breaking ties in a prefix

At each search step the already assigned points P partition the seven
new rows into classes with identical prefixes. Within each class we may
move the next column's ones to the lowest indexed rows. The argument
uses an extremal swap and requires no distinctness of the rows.
-/
@[expose] public section
open Finset
namespace C1484.Seven

abbrev RowRen := Equiv.Perm (Fin 7)
abbrev Column := Finset (Fin 7)

def permSide (σ : RowRen) (X : Side) : Side := fun i => (X i).map σ.toEmbedding

@[simp] theorem permSide_mem {X : Side} {σ : RowRen} {i : Point} {r : Fin 7} :
    r ∈ permSide σ X i ↔ σ.symm r ∈ X i := mem_map_equiv

@[simp] theorem permSide_refl (X : Side) : permSide (Equiv.refl _) X = X := by
  funext i
  ext r
  simp

theorem permSide_trans (σ τ : RowRen) (X : Side) :
    permSide τ (permSide σ X) = permSide (σ.trans τ) X := by
  funext i
  rw [permSide,permSide,permSide,map_map]
  rfl

theorem permSide_row (σ : RowRen) (X : Side) (r : Fin 7) :
    traceRow (permSide σ X) r = traceRow X (σ.symm r) := by
  ext i
  simp

@[simp] theorem permSide_hits (σ : RowRen) (X : Side) (q : Finset Point) :
    hits (permSide σ X) q ↔ hits X q := by
  simp only [hits,permSide_row]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨_,h⟩
  · rintro ⟨r,h⟩
    exact ⟨σ r,by simpa using h⟩

@[simp] theorem permSide_degree (σ : RowRen) (X : Side) (i : Point) :
    (permSide σ X i).card = (X i).card := card_map _

@[simp] theorem permSide_meetings (σ : RowRen) (A : Array6) (X : Side) (i j : Point) :
    meetings A (permSide σ X) i j = meetings A X i j := by
  simp only [meetings,permSide,← map_inter,card_map]

theorem permSide_admissible (σ : RowRen) (A : Array6) (X : Side) :
    Admissible A (permSide σ X) ↔ Admissible A X := by
  simp only [Admissible,Extension,permSide_row,permSide_hits,permSide_degree,permSide_meetings]
  have e : (∀ r, (traceRow X (σ.symm r)).card = 7) ↔ ∀ r, (traceRow X r).card = 7 :=
    ⟨fun h r => by simpa using h (σ r), fun h r => h _⟩
  rw [e]

theorem permSide_missed (σ τ : RowRen) (A : Array6) (X Y : Side) :
    missed A (permSide σ X) (permSide τ Y) = missed A X Y := by
  ext q
  simp only [missed,mem_filter,permSide_hits]

/-- Choose lower row indices first whenever two assigned prefixes agree. -/
def OrderedStep (X : Side) (P : Finset Point) (c : Column) : Prop :=
  ∀ r s : Fin 7, r < s → (∀ i ∈ P, r ∈ X i ↔ s ∈ X i) → s ∈ c → r ∈ c

instance (X : Side) (P : Finset Point) (c : Column) : Decidable (OrderedStep X P c) := by
  unfold OrderedStep
  infer_instance

private theorem lowering {c : Column} {r s : Fin 7}
    (lt : r < s) (out : r ∉ c) (inside : s ∈ c) :
    (∑ a ∈ c.map (Equiv.swap r s).toEmbedding, a.val) < ∑ a ∈ c, a.val := by
  rw [sum_map, ← add_sum_erase _ _ inside, ← add_sum_erase _ (fun a => a.val) inside]
  have un : (∑ a ∈ c.erase s, ((Equiv.swap r s).toEmbedding a).val) =
      ∑ a ∈ c.erase s, a.val := by
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨hs,ha⟩ := mem_erase.mp ha
    have hr : a ≠ r := fun eq => out (eq ▸ ha)
    change ((Equiv.swap r s) a).val = _
    rw [Equiv.swap_apply_of_ne_of_ne hr hs]
  rw [un]
  exact Nat.add_lt_add_right (by simpa using lt) _

private theorem swap_same {c : Column} {r s : Fin 7} (tie : r ∈ c ↔ s ∈ c) :
    c.map (Equiv.swap r s).toEmbedding = c := by
  ext a
  rw [mem_map_equiv,Equiv.symm_swap]
  by_cases ar : a = r
  · simpa [ar] using tie.symm
  by_cases as : a = s
  · simpa [as] using tie
  rw [Equiv.swap_apply_of_ne_of_ne ar as]

theorem order_step (X : Side) (P : Finset Point) (v : Point) :
    ∃ σ : RowRen, (∀ i ∈ P, permSide σ X i = X i) ∧
      OrderedStep X P (permSide σ X v) := by
  classical
  let keep := fun σ : RowRen => ∀ i ∈ P, permSide σ X i = X i
  let S := (univ : Finset Column).filter fun c => ∃ σ : RowRen, keep σ ∧ permSide σ X v = c
  have mem (σ : RowRen) (h : keep σ) : permSide σ X v ∈ S :=
    mem_filter.mpr ⟨mem_univ _,σ,h,rfl⟩
  have ne : S.Nonempty := ⟨_,mem (Equiv.refl _) (by simp [keep])⟩
  obtain ⟨c,mc,minimal⟩ := exists_min_image S (fun c => ∑ r ∈ c, r.val) ne
  obtain ⟨_,σ,h,rfl⟩ := mem_filter.mp mc
  refine ⟨σ,h,?_⟩
  intro r s lt tie inside
  by_contra out
  let τ := Equiv.swap r s
  have still : keep (σ.trans τ) := by
    intro i hi
    rw [← permSide_trans]
    change (permSide σ X i).map τ.toEmbedding = _
    rw [h i hi]
    exact swap_same (tie i hi)
  have low := minimal _ (mem _ still)
  rw [← permSide_trans] at low
  exact (not_lt_of_ge low) (lowering lt out inside)

end C1484.Seven
