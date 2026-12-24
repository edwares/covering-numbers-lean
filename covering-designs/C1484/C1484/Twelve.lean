module

public import LeapsInBounds.Statements.CoveringDesign
public import CoveringDesigns.C12_6_3.Structural.Branching

@[expose] public section

/-! Bridge from Rob Gardiner's formalization of the GPPT bound
to the Leaps in Bounds definition. The two definitions are definitionally equal. -/
open LeapsInBounds.CoveringDesign

theorem C1484.twelve : LowerBound 12 6 3 15 := by
  intro B h
  exact CoveringDesigns.GPPTStructural.lower_bound_fifteen (C := B) (by simp) h
