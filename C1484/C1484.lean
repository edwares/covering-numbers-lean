module

public import C1484.Upper
public import C1484.Reduction
public import C1484.Twelve
public import C1484.Thirteen
public import C1484.SevenDemand
public import C1484.SevenExtract
public import C1484.SevenProjection
public import C1484.SevenOrbits

@[expose] public section

/-! Public results. Only the lower bound of 24 needs the endpoint enumeration. -/
open LeapsInBounds.CoveringDesign

namespace C1484

theorem lower23 : LowerBound 14 8 4 23 := lower23_of_link thirteen

theorem interval : LowerBound 14 8 4 23 ∧ UpperBound 14 8 4 24 := ⟨lower23, upper⟩

theorem pivot {B : Design} (h : IsCovering 14 8 4 B) (sz : B.card = 23) : Pivot B :=
  choosePair thirteen twelve h sz

theorem lower_of_demand (check : EndpointDemand) : LowerBound 14 8 4 24 :=
  lower_of_inputs thirteen twelve check

/-- The only input is a proof of demand for each normalized class. -/
theorem lower_of_classes (checks : ∀ k : Fin 7, Seven.ClassDemand k) :
    LowerBound 14 8 4 24 := lower_of_demand (Seven.reduction.mpr checks)

/-- The published demand calculation can be performed on pairs of arrays. -/
theorem lower_of_pairs (checks : ∀ k : Fin 7, Seven.PairDemand k) :
    LowerBound 14 8 4 24 := lower_of_classes fun k => Seven.class_of_pairs (checks k)

open Finset in
/-- An alternative route for any direct obstruction to the three residual
rows. This never assumes that an obstruction proves demand at least 27. -/
theorem lower_of_blocked (checks : ∀ k : Fin 7, Seven.PairBlocked k) :
    LowerBound 14 8 4 24 := by
  intro B h
  by_contra bad
  have size : B.card = 23 := by
    have := lower23 B h
    omega
  obtain ⟨x,y,xy,dx,dy,pair⟩ := pivot h size
  have part := endpointPart h xy dx dy pair
  have hn : (univ \ ({x,y} : Block)).card = 12 := by
    rw [card_sdiff_of_subset (subset_univ _),card_pair xy]
    simp
  let e := ((univ \ ({x,y} : Block)).orderEmbOfFin hn).toEmbedding
  have he : univ.map e = univ \ ({x,y} : Block) := map_orderEmbOfFin_univ _ hn
  obtain ⟨k,π,key⟩ := Seven.normalize part he
  have he' : univ.map (π.toEmbedding.trans e) = univ \ ({x,y} : Block) := by
    rw [← map_map,map_univ_equiv,he]
  obtain ⟨X,Y,hx,hy,eq⟩ := Seven.extract_pair part he' key
  obtain ⟨R,sz,cov⟩ := residualPart h size part he'
  rw [← eq] at cov
  exact checks k X Y hx hy R sz cov

end C1484
