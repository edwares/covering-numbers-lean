module

public import C1484.SevenExtract

/-!
# Group witnesses for the direct and numerical reductions

Each group supplies lower bounds on the number of possible fourth
points. A common triple can be forced even when the fourth point
depends on both sides. No enumeration or computation is assumed.
-/
@[expose] public section
open Finset
namespace C1484.Seven

def missingCore (A : Array6) (T : Finset Point) :=
  univ.filter fun z => z ∉ T ∧ ¬ hits A (insert z T)

def missingSide (A : Array6) (X : Side) (T : Finset Point) :=
  (missingCore A T).filter fun z => ¬ hits X (insert z T)

/-- The two lower bounds may be chosen independently for each triple.
They need not be exact minima. -/
def GroupForces (A : Array6) (L R : Finset Side) (T : Finset Point) : Prop :=
  T.card = 3 ∧ ∃ l r : ℕ,
    (∀ X ∈ L, l ≤ (missingSide A X T).card) ∧
    (∀ Y ∈ R, r ≤ (missingSide A Y T).card) ∧
    (missingCore A T).card < l + r

variable {A : Array6} {L R : Finset Side} {T : Finset Point}
  {X Y : Side} {F : Family}

/-- The fourth point occurs inside the quantification over the sides. -/
theorem group_witness (h : GroupForces A L R T) (x : X ∈ L) (y : Y ∈ R) :
    ∃ z ∉ T, insert z T ∈ missed A X Y := by
  obtain ⟨sz,l,r,lo,hi,larger⟩ := h
  have left := lo X x
  have right := hi Y y
  have sub : missingSide A X T ∪ missingSide A Y T ⊆ missingCore A T :=
    union_subset (filter_subset ..) (filter_subset ..)
  have ub := card_le_card sub
  have sum := card_union_add_card_inter (missingSide A X T) (missingSide A Y T)
  have pos : 0 < (missingSide A X T ∩ missingSide A Y T).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨hx,hy⟩ := mem_inter.mp hz
  obtain ⟨core,nx⟩ := mem_filter.mp hx
  obtain ⟨_,out,na⟩ := mem_filter.mp core
  exact ⟨z,out,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_insert_of_notMem out,sz]⟩,na,nx,(mem_filter.mp hy).2⟩⟩

theorem group_covered (forced : ∀ T ∈ F, GroupForces A L R T)
    (x : X ∈ L) (y : Y ∈ R) {B : Rows} (cov : covers B (missed A X Y)) :
    covers B F := by
  intro T hT
  obtain ⟨z,_,hz⟩ := group_witness (forced T hT) x y
  obtain ⟨u,hu⟩ := cov _ hz
  exact ⟨u,(subset_insert z T).trans hu⟩

theorem group_demand (forced : ∀ T ∈ F, GroupForces A L R T)
    (x : X ∈ L) (y : Y ∈ R) :
    (∑ i : Point, demand F i) ≤ ∑ i : Point, demand (missed A X Y) i := by
  apply sum_le_sum
  intro i _
  have sub (j : Point) : third F i j ⊆ third (missed A X Y) i j := by
    unfold third
    split
    · exact Subset.rfl
    intro k hk
    obtain ⟨hu,ni,nj,T,hT,ti,tj,tk⟩ := mem_filter.mp hk
    obtain ⟨z,_,hz⟩ := group_witness (forced T hT) x y
    exact mem_filter.mpr ⟨hu,ni,nj,_,hz,mem_insert_of_mem ti,
      mem_insert_of_mem tj,mem_insert_of_mem tk⟩
  unfold demand
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro j _
  exact Nat.div_le_div_right (Nat.add_le_add_right (card_le_card (sub j)) 5)

/-- Demand 25 on the forced triples suffices to exclude the pair directly.
The stronger numerical target would need 27 instead. -/
theorem group_blocked (forced : ∀ T ∈ F, GroupForces A L R T)
    (large : 25 ≤ ∑ i : Point, demand F i)
    (x : X ∈ L) (y : Y ∈ R) (B : Rows) (sz : ∀ u, (B u).card = 8) :
    ¬ covers B (missed A X Y) := by
  intro cov
  have := residualBound sz (group_covered forced x y cov)
  omega

end C1484.Seven
