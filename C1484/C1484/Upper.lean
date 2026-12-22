module

public import LeapsInBounds.Statements.CoveringDesign
public import Mathlib.Data.Finset.Powerset

/-!
R. Belic's 1997 covering on the labels 0 through 13.
The kernel checks both the sizes and the finite coverage test.
-/

@[expose] public section

open Finset LeapsInBounds.CoveringDesign
namespace C1484
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def blocks : Finset (Finset (Fin 14)) :=
  {{0, 1, 2, 3, 4, 5, 10, 11},
   {0, 1, 2, 4, 5, 8, 9, 13},
   {0, 1, 2, 4, 6, 7, 11, 12},
   {0, 1, 3, 4, 5, 6, 12, 13},
   {0, 1, 3, 4, 7, 8, 9, 11},
   {0, 1, 3, 5, 7, 8, 10, 13},
   {0, 1, 4, 6, 8, 9, 10, 12},
   {0, 1, 4, 6, 10, 11, 12, 13},
   {0, 2, 3, 5, 6, 7, 10, 12},
   {0, 2, 3, 8, 9, 10, 11, 13},
   {0, 2, 6, 7, 8, 9, 12, 13},
   {0, 3, 5, 6, 8, 9, 11, 12},
   {0, 4, 5, 7, 9, 10, 11, 13},
   {1, 2, 3, 5, 7, 9, 11, 13},
   {1, 2, 3, 6, 7, 8, 12, 13},
   {1, 2, 4, 7, 8, 10, 11, 13},
   {1, 2, 5, 6, 9, 10, 12, 13},
   {1, 3, 6, 7, 9, 10, 11, 12},
   {1, 4, 5, 6, 7, 9, 10, 12},
   {1, 5, 6, 7, 8, 11, 12, 13},
   {2, 3, 4, 5, 7, 8, 9, 10},
   {2, 3, 4, 6, 9, 11, 12, 13},
   {2, 4, 5, 6, 8, 10, 11, 12},
   {3, 4, 6, 7, 8, 10, 12, 13}}

theorem blockCount : blocks.card = 24 := by decide +kernel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
theorem blockSize : ∀ b ∈ blocks, b.card = 8 := by
  unfold blocks
  decide +kernel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
theorem finiteCover :
    ∀ T ∈ (univ : Finset (Fin 14)).powersetCard 4, ∃ b ∈ blocks, T ⊆ b := by
  unfold blocks
  decide +kernel

theorem isCover : IsCovering 14 8 4 blocks := by
  refine ⟨blockSize, ?_⟩
  intro T hT
  exact finiteCover T (mem_powersetCard.mpr ⟨subset_univ _, hT⟩)

theorem upper : UpperBound 14 8 4 24 :=
  ⟨blocks, isCover, blockCount.le⟩

end C1484
