module
public import C1484.SevenRows

/-!
# Incremental checks for one-sided enumeration

A node stores only the columns assigned on P. Every new triple has two
points in P and the new point v. The row capacity tests include lower
bounds so a row cannot be left too short even at the final step.
-/
@[expose] public section
open Finset
namespace C1484.Seven

def partialRow (X : Side) (P : Finset Point) (r : Fin 7) : Finset Point :=
  P.filter fun i => r ∈ X i

def Capacity (X : Side) (P : Finset Point) : Prop :=
  ∀ r, (partialRow X P r).card ≤ 7 ∧
    7 ≤ (partialRow X P r).card + (12 - P.card)

instance (X : Side) (P : Finset Point) : Decidable (Capacity X P) := by
  unfold Capacity
  infer_instance

def PrefixOK (A : Array6) (P : Finset Point) (X : Side) : Prop :=
  Capacity X P ∧ ∀ q ⊆ P, q.card = 3 → hits A q ∨ hits X q

def Advance (A : Array6) (P : Finset Point) (v : Point) (Y : Side) : Prop :=
  Capacity Y (insert v P) ∧
  (∀ i ∈ P, 3 ≤ meetings A Y v i ∧
    ((Y v).card = 3 ∨ (Y i).card = 3 → meetings A Y v i = 3)) ∧
  ∀ q ∈ P.powersetCard 2, hits A (insert v q) ∨ hits Y (insert v q)

instance (A : Array6) (P : Finset Point) (v : Point) (Y : Side) :
    Decidable (Advance A P v Y) := by
  unfold Advance
  infer_instance

def Agrees (P : Finset Point) (X Y : Side) : Prop := ∀ i ∈ P, X i = Y i

variable {A : Array6} {P : Finset Point} {v : Point} {X Y Z : Side}

theorem Agrees.hits_iff (e : Agrees P X Y) {q : Finset Point} (s : q ⊆ P) :
    hits X q ↔ hits Y q := by
  unfold hits
  apply exists_congr
  intro r
  simp only [Finset.subset_iff, in_traceRow]
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [e i (s hi)]

theorem Agrees.insert_update (e : Agrees P X Y) (v : Point) :
    Agrees (insert v P) (Function.update X v (Y v)) Y := by
  intro i hi
  by_cases eq : i = v
  · simp [eq]
  rw [Function.update_of_ne eq, e i ((mem_insert.mp hi).resolve_left eq)]

theorem capacity_of_agrees (a : Extension A Y) (e : Agrees P X Y) : Capacity X P := by
  intro r
  have eq : partialRow X P r = traceRow Y r ∩ P := by
    ext i
    simp only [partialRow,mem_filter,mem_inter,in_traceRow]
    exact ⟨fun h => ⟨e i h.1 ▸ h.2,h.1⟩,fun h => ⟨h.2,(e i h.2).symm ▸ h.1⟩⟩
  rw [eq]
  have sz := a.1 r
  have le := card_le_card (sdiff_subset_sdiff (subset_univ (traceRow Y r)) (Subset.refl P))
  rw [card_sdiff_of_subset (subset_univ P),card_univ,Fintype.card_fin] at le
  have sum := card_sdiff_add_card_inter (traceRow Y r) P
  have ub := card_le_card (inter_subset_left (s₁ := traceRow Y r) (s₂ := P))
  omega

theorem advance_of_agrees (ca : Common A) (a : Admissible A Y)
    (fresh : v ∉ P) (e : Agrees (insert v P) X Y) : Advance A P v X := by
  refine ⟨capacity_of_agrees a.1 e,?_,?_⟩
  · intro i hi
    have ne : v ≠ i := fun eq => fresh (eq.symm ▸ hi)
    have ev := e v (mem_insert_self ..)
    have ei := e i (mem_insert_of_mem hi)
    have eq : meetings A X v i = meetings A Y v i := by rw [meetings,ev,ei]; rfl
    rw [eq,ev,ei]
    refine ⟨meetings_min ca a.1 ne,?_⟩
    rintro (h|h)
    · exact a.2.2 _ h _ ne
    · rw [meetings,inter_comm (A v),inter_comm (Y v)]
      exact a.2.2 _ h _ ne.symm
  · intro q hq
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hq
    have out : v ∉ q := fun hv => fresh (sub hv)
    have eq := e.hits_iff (insert_subset_insert v sub)
    rw [eq]
    exact a.1.2 _ (by rw [card_insert_of_notMem out,sz])

theorem prefix_step (h : PrefixOK A P X) (e : Agrees P X Y)
    (step : Advance A P v Y) : PrefixOK A (insert v P) Y := by
  refine ⟨step.1,?_⟩
  intro q sub sz
  by_cases hv : v ∈ q
  · have old : q.erase v ⊆ P := by
      intro i hi
      obtain ⟨ne,hi⟩ := mem_erase.mp hi
      exact (mem_insert.mp (sub hi)).resolve_left ne
    have card : (q.erase v).card = 2 := by rw [card_erase_of_mem hv,sz]
    have cover := step.2.2 _ (mem_powersetCard.mpr ⟨old,card⟩)
    rwa [insert_erase hv] at cover
  · have old : q ⊆ P := by
      intro i hi
      exact (mem_insert.mp (sub hi)).resolve_left (fun eq => hv (eq ▸ hi))
    rw [← e.hits_iff old]
    exact h.2 _ old sz

theorem prefix_start (A : Array6) (X : Side) : PrefixOK A ∅ X := by
  refine ⟨by simp [Capacity,partialRow],?_⟩
  intro q sub sz
  have := card_le_card sub
  simp [sz] at this

theorem prefix_finish (ca : Common A) (h : PrefixOK A univ X) : Admissible A X := by
  apply admissible_of_extension ca
  refine ⟨fun r => ?_,fun q => h.2 q (subset_univ _)⟩
  have x := h.1 r
  simp only [partialRow, card_univ, Fintype.card_fin, Nat.sub_self, Nat.add_zero] at x
  exact le_antisymm x.1 x.2

end C1484.Seven
