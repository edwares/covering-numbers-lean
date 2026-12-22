module

import C1484.SevenQuickBoard
import C1484.SevenSlices
import CoveringDesigns.Foundations.StandardAxioms

/-!
Independent contracts for the executable reference catalog, the
row symmetries and the packed certificate checkers. These checks are
independent of the generated boards and of the final pair reduction.
-/
open Finset C1484 C1484.Seven C1484.Seven.Packed

example (k : Fin 7) (X : Side) (a : Admissible (rep k) X) :
    ∃ Y ∈ catalog k, ∃ σ : Equiv.Perm (Fin 7),
      ∀ i, Y i = (X i).map σ.toEmbedding :=
  catalog_complete k X a

example (k : Fin 7) (X : Side) :
    Admissible (rep k) X ↔ ∃ σ : Equiv.Perm (Fin 7), permSide σ X ∈ catalog k :=
  catalog_iff k X

example (k : Fin 7) : CatalogBlocked k ↔ PairBlocked k := catalog_blocked_iff k

example (A : Array6) (D P : Finset Point) (B T : Board) (v : Point) (S : List Offset)
    (h : Contains A D P B) (ca : Common A) (fresh : v ∉ P)
    (checked : boardCheck A P v D B T S = 0) :
    Contains A D (insert v P) T :=
  h.extend ca fresh checked

example (A : Array6) (P : Finset Point) (B T : Board) (v z : Point) (S : List Offset)
    (h : ContainsHigh A z P B) (ca : Common A) (fresh : v ∉ P)
    (checked : highCheck A P v z B T S = 0) :
    ContainsHigh A z (insert v P) T :=
  h.extend ca fresh checked

example (A : Array6) (P : Finset Point) (B T : Board) (v z : Point) (S : List Offset)
    (h : ContainsHigh A z P B) (ca : Common A) (fresh : v ∉ P)
    (checked : quickCheck A P v z B T S = 0) :
    ContainsHigh A z (insert v P) T :=
  h.extendQuick ca fresh checked

#guard_standard_axioms C1484.Seven.permSide_hits C1484.Seven.permSide_admissible
  C1484.Seven.permSide_missed C1484.Seven.order_step C1484.Seven.advance_of_agrees
  C1484.Seven.prefix_step C1484.Seven.side_mass C1484.Seven.search_sound
  C1484.Seven.search_complete C1484.Seven.branch_complete C1484.Seven.catalog_complete
  C1484.Seven.catalog_sound C1484.Seven.catalog_iff C1484.Seven.catalog_blocked_iff
  C1484.Seven.Packed.viable_on C1484.Seven.Packed.routedMask_at
  C1484.Seven.Packed.Contains.extend C1484.Seven.Packed.Contains.finish
  C1484.Seven.Packed.ContainsHigh.extend C1484.Seven.Packed.ContainsHigh.finish
  C1484.Seven.Packed.ContainsHigh.extendQuick C1484.Seven.Packed.highBudget_on
  C1484.Seven.Packed.quick_on C1484.Seven.Packed.someBit_cut

#print axioms C1484.Seven.catalog_iff
#print axioms C1484.Seven.catalog_blocked_iff
#print axioms C1484.Seven.Packed.Contains.extend
#print axioms C1484.Seven.Packed.ContainsHigh.extend
#print axioms C1484.Seven.Packed.ContainsHigh.extendQuick
#check C1484.Seven.catalog_complete
#check C1484.Seven.catalog_sound
#check C1484.Seven.catalog_iff
#check C1484.Seven.Packed.Contains.extend
#check C1484.Seven.Packed.ContainsHigh.extend
#check C1484.Seven.Packed.ContainsHigh.extendQuick
