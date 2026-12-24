module

public import ResidualCapacity.Basic

/-!
# Uniform bounds for two families of residual obligations

U contains the obligations left after a common set of rows. Each side
specifies the obligations it still misses, as a subset of U. For any
choice X and Y, the residual rows must cover X ∩ Y.
-/
@[expose] public section
open Finset
namespace ResidualCapacity

abbrev Family (V : Type*) := Finset (Finset V)

variable {V I : Type*} [DecidableEq V] [Fintype V]

/-- Only exact one-mark extensions count here. The two missing sides
must refer to the same obligation, even when U has mixed set sizes. -/
def extra (U : Family V) (S : Finset V) :=
  (univ \ S).filter fun z => insert z S ∈ U

theorem extra_mono {X U : Family V} (sub : X ⊆ U) (S : Finset V) :
    extra X S ⊆ extra U S := by
  intro z hz
  obtain ⟨outside,m⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨outside,sub m⟩

theorem extra_inter (X Y : Family V) (S : Finset V) :
    extra (X ∩ Y) S = extra X S ∩ extra Y S := by
  ext z
  simp only [extra,mem_inter,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem extra_le_total (U : Family V) (S : Finset V) :
    (extra U S).card ≤ total (shadow U) S := by
  unfold extra total shadow
  rw [card_eq_sum_ones,sum_filter]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : insert z S ∈ U
  · have h : ∃ q ∈ U, insert z S ⊆ q := ⟨_,hz,Subset.rfl⟩
    simp [hz,h]
  · simp [hz]

/-- Information common to a whole catalog. Any certified lower bounds
may be used, so computing exact minima is optional. -/
def SideBounds (U : Family V) (L : Finset (Family V)) (l : Finset V → ℕ) : Prop :=
  ∀ X ∈ L, X ⊆ U ∧ ∀ S, l S ≤ (extra X S).card

def gap (U : Family V) (l r : Finset V → ℕ) (S : Finset V) :=
  l S + r S - (extra U S).card

def commonDemand (U : Family V) (l r c : Finset V → ℕ) (S : Finset V) :=
  rounded (gap U l r S) (c S)

variable {U X Y : Family V} {L H : Finset (Family V)} {l r c : Finset V → ℕ}

theorem gap_le (left : SideBounds U L l) (right : SideBounds U H r)
    (x : X ∈ L) (y : Y ∈ H) (S : Finset V) :
    gap U l r S ≤ (extra (X ∩ Y) S).card := by
  obtain ⟨sx,lx⟩ := left X x
  obtain ⟨sy,ry⟩ := right Y y
  have ub := card_le_card (union_subset (extra_mono sx S) (extra_mono sy S))
  have eq := card_union_add_card_inter (extra X S) (extra Y S)
  have lo := Nat.add_le_add (lx S) (ry S)
  rw [gap,extra_inter]
  omega

variable [Fintype I] {R : I → Finset V}

/-- Even the identity of the additional marks may vary with X and Y. -/
theorem common_supported (left : SideBounds U L l) (right : SideBounds U H r)
    (x : X ∈ L) (y : Y ∈ H) (cap : Fits R c) (cov : Covers R (X ∩ Y)) :
    Supported R (commonDemand U l r c) := by
  intro S
  apply rounded_le
  have required := (gap_le left right x y S).trans (extra_le_total _ S)
  have actual := required.trans (total_le_slots (shadow_supported cov) S)
  apply actual.trans
  calc
    _ ≤ ∑ _ ∈ through R S, c S :=
      sum_le_sum fun u hu => cap S u (mem_filter.mp hu).2
    _ = _ := by simp

theorem two_link_bound (left : SideBounds U L l) (right : SideBounds U H r)
    (x : X ∈ L) (y : Y ∈ H) (cap : Fits R c) (cov : Covers R (X ∩ Y)) (n : ℕ) :
    (∑ i : V, iterate c (commonDemand U l r c) n {i}) ≤ ∑ u, (R u).card :=
  iterated_bound cap (common_supported left right x y cap cov) n

/-- A single strict inequality excludes every choice from the two catalogs. -/
theorem two_link_excluded (left : SideBounds U L l) (right : SideBounds U H r)
    (k n b : ℕ)
    (large : b * k < ∑ i : V, iterate (slots k) (commonDemand U l r (slots k)) n {i}) :
    ∀ X ∈ L, ∀ Y ∈ H, ∀ R : I → Finset V,
      Fintype.card I ≤ b → (∀ u, (R u).card ≤ k) → ¬ Covers R (X ∩ Y) := by
  intro X x Y y R count width cov
  have h := two_link_bound left right x y (slots_fit width) cov n
  have cap : (∑ u, (R u).card) ≤ b * k := by
    calc
      _ ≤ ∑ _ : I, k := sum_le_sum fun u _ => width u
      _ = Fintype.card I * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ count
  exact (not_le.mpr large) (h.trans cap)

end ResidualCapacity
