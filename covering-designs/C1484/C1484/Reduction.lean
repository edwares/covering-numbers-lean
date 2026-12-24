module

public import C1484.Pivot
public import C1484.ResidualDemand
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
A lower-bound reduction with three explicit proof obligations.
The endpoint obligation quantifies over twenty rows alone.
It does not assume that they extend to a covering.
-/
@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1484

def Endpoints (H : Design) (x y : Label) : Prop :=
  x ≠ y ∧ H.card = 20 ∧ degree H x = 13 ∧ degree H y = 13 ∧
  (∀ b ∈ H, b.card = 8 ∧ (x ∈ b ∨ y ∈ b)) ∧
  ∀ T : Block, T.card = 4 → (x ∈ T ∨ y ∈ T) → ∃ b ∈ H, T ⊆ b

def uncovered (H : Design) (e : Point ↪ Label) : Family :=
  ((univ : Finset Point).powersetCard 4).filter fun T => ∀ b ∈ H, ¬ T.map e ⊆ b

/-- This is the mathematical obligation behind the enumeration in Section 3.
No catalog, count or program output is used to discharge it here. -/
def EndpointDemand : Prop :=
  ∀ (H : Design) (x y : Label), Endpoints H x y →
    ∀ e : Point ↪ Label, univ.map e = univ \ ({x,y} : Block) →
      27 ≤ ∑ i : Point, demand (uncovered H e) i

def starPair (B : Design) (x y : Label) := through B {x} ∪ through B {y}

theorem star_mem (B : Design) (x y : Label) (b : Block) :
    b ∈ starPair B x y ↔ b ∈ B ∧ (x ∈ b ∨ y ∈ b) := by
  simp only [starPair, through, mem_union, mem_filter, singleton_subset_iff]
  tauto

theorem endpointPart {B : Design} (h : IsCovering 14 8 4 B)
    {x y : Label} (xy : x ≠ y) (dx : degree B x = 13)
    (dy : degree B y = 13) (pair : mult B x y = 6) :
    Endpoints (starPair B x y) x y := by
  have ix : through B {x} ∩ through B {y} = through B {x,y} := by
    ext b
    simp only [through, mem_inter, mem_filter, insert_subset_iff, singleton_subset_iff]
    tauto
  have size := card_union_add_card_inter (through B {x}) (through B {y})
  rw [ix] at size
  change (starPair B x y).card + mult B x y = degree B x + degree B y at size
  refine ⟨xy, by omega, ?_, ?_, ?_, ?_⟩
  · have eq : through (starPair B x y) {x} = through B {x} := by
      ext b
      simp only [through, mem_filter, star_mem, singleton_subset_iff]
      tauto
    unfold degree
    rw [eq]
    exact dx
  · have eq : through (starPair B x y) {y} = through B {y} := by
      ext b
      simp only [through, mem_filter, star_mem, singleton_subset_iff]
      tauto
    unfold degree
    rw [eq]
    exact dy
  · intro b hb
    obtain ⟨hb', hit⟩ := (star_mem B x y b).mp hb
    exact ⟨h.1 b hb', hit⟩
  · intro T ht hit
    obtain ⟨b,hb,sub⟩ := h.2 T ht
    exact ⟨b,(star_mem B x y b).mpr ⟨hb, hit.imp (fun hx => sub hx) (fun hy => sub hy)⟩,sub⟩

theorem residualPart {B : Design} (h : IsCovering 14 8 4 B) (size : B.card = 23)
    {x y : Label} (part : Endpoints (starPair B x y) x y)
    {e : Point ↪ Label} (he : univ.map e = univ \ ({x,y} : Block)) :
    ∃ R : Rows, (∀ u, (R u).card = 8) ∧ covers R (uncovered (starPair B x y) e) := by
  let H := starPair B x y
  have sub : H ⊆ B := fun b hb => ((star_mem B x y b).mp hb).1
  have hc : (B \ H).card = 3 := by
    rw [card_sdiff_of_subset sub, size, show H.card = 20 from part.2.1]
  obtain ⟨b₀,b₁,b₂,_,_,_,eq⟩ := card_eq_three.mp hc
  let r : Fin 3 → Block := fun i =>
    if i = 0 then b₀ else if i = 1 then b₁ else b₂
  have inside : ∀ u, r u ∈ B \ H := by
    intro u
    rw [eq]
    fin_cases u <;> simp [r]
  have onto : ∀ b ∈ B \ H, ∃ u, r u = b := by
    rw [eq]
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  refine ⟨fun u => restrictRow e (r u), ?_, ?_⟩
  · intro u
    obtain ⟨mem, out⟩ := mem_sdiff.mp (inside u)
    have misses : ¬(x ∈ r u ∨ y ∈ r u) :=
      fun hit => out ((star_mem B x y _).mpr ⟨mem,hit⟩)
    have erase : r u \ ({x,y} : Block) = r u := by
      ext i
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · exact fun z => z.1
      · intro hi
        refine ⟨hi, ?_⟩
        rintro (rfl|rfl)
        · exact misses (.inl hi)
        · exact misses (.inr hi)
    rw [← card_map (f := e), restrictMap he, erase, h.1 _ mem]
  · intro q hq
    obtain ⟨four,missed⟩ := mem_filter.mp hq
    have card : (q.map e).card = 4 := by rw [card_map, (mem_powersetCard.mp four).2]
    obtain ⟨b,hb,bs⟩ := h.2 _ card
    obtain ⟨u,hu⟩ := onto b (mem_sdiff.mpr ⟨hb, fun bh => missed b bh bs⟩)
    refine ⟨u,?_⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, hu.symm ▸ bs (mem_map.mpr ⟨i,hi,rfl⟩)⟩

theorem lower_of_inputs
    (link : LowerBound 13 7 3 13)
    (twin : LowerBound 12 6 3 15)
    (demandCheck : EndpointDemand) : LowerBound 14 8 4 24 := by
  intro B h
  by_contra bad
  have size : B.card = 23 := by
    have := lower23_of_link link B h
    omega
  obtain ⟨x,y,xy,dx,dy,pair⟩ := choosePair link twin h size
  have part := endpointPart h xy dx dy pair
  have hn : (univ \ ({x,y} : Block)).card = 12 := by
    rw [card_sdiff_of_subset (subset_univ _), card_pair xy]; simp
  let e := ((univ \ ({x,y} : Block)).orderEmbOfFin hn).toEmbedding
  have he : univ.map e = univ \ ({x,y} : Block) := map_orderEmbOfFin_univ _ hn
  obtain ⟨R,sz,cov⟩ := residualPart h size part he
  exact obstruction _ (demandCheck _ x y part e he) R sz cov

end C1484
