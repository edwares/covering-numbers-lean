import LeapsInBounds.Proofs.QuadThirty
import LeapsInBounds.Proofs.QuadBounds
import LeapsInBounds.Proofs.QuadShort
import LeapsInBounds.Proofs.QuadPure
import LeapsInBounds.Proofs.QuadAlign
import LeapsInBounds.Proofs.QuadFamily
import LeapsInBounds.Proofs.QuadCut
import LeapsInBounds.Proofs.QuadFrame
open LeapsInBounds.CoveringDesign LeapsInBounds.Proofs
#check QuadFrame.lower35
#check QuadFrame.exact35
#check QuadFrame.exact_73_37_4
example : LowerBound 73 37 4 30 := QuadFrame.lower_73_37_4
example : UpperBound 73 37 4 30 := QuadPlanes.upper_73_37_4
#print axioms QuadFrame.census
#print axioms QuadFrame.lower35
#print axioms QuadFrame.exact35
#print axioms QuadFrame.lower_73_37_4
#print axioms QuadFrame.exact_73_37_4
#check QuadLinks.repeated
#check QuadCut.smallCover
#check QuadCut.fullCover
#print axioms QuadLinks.balance
#print axioms QuadLinks.linkTriple
#print axioms QuadLinks.repeated
#print axioms QuadMarked.smallImpossible
#print axioms QuadMarked.balanced
#print axioms QuadMarked.pencilImpossible
#print axioms QuadCut.splitCover
#print axioms QuadCut.fewBad
#print axioms QuadCut.smallCover
#print axioms QuadCut.fullCover
#check QuadFamily.lowerIf
#print axioms QuadFamily.double
#print axioms QuadFamily.lowLimit
#print axioms QuadFamily.noShort
#print axioms QuadFamily.only17
#print axioms QuadFamily.finish17
#print axioms QuadFamily.lowerIf
#print axioms QuadFamily.regularOrLow
#check QuadAlign.reduce17
#print axioms QuadAlign.samePartners
#print axioms QuadAlign.matchSmall
#print axioms QuadAlign.matchFull
#print axioms QuadAlign.glue
#print axioms QuadAlign.reduce17
#check QuadTrace.atLow
#check QuadTrace.fourTrace
#check QuadPure.nonResidue
#print axioms QuadTrace.atLow
#print axioms QuadTrace.edges
#print axioms QuadTrace.fourTrace
#print axioms QuadPure.heavier
#print axioms QuadPure.divisible
#print axioms QuadPure.scaled
#print axioms QuadPure.lowDivides
#print axioms QuadPure.nonResidue
#check QuadMax.manyPeaks
#check QuadMax.singles
#check QuadShort.lower29
#check QuadShort.reduce
#print axioms QuadMax.manyPeaks
#print axioms QuadMax.atMostTwo
#print axioms QuadMax.noCommon
#print axioms QuadMax.singles
#print axioms QuadShort.single
#print axioms QuadShort.limit
#print axioms QuadShort.lower29
#print axioms QuadShort.reduce
#check QuadTable.localTests
#check QuadBounds.lower29
#check QuadBounds.lowerExcept17
#check QuadBounds.exactExcept17
#check QuadBounds.regular15
#check QuadBounds.exact_41_21_4
#check QuadBounds.exact_49_25_4
#check QuadBounds.exact_57_29_4
#check QuadBounds.exact_65_33_4
#check QuadBounds.exact_73_37_4
#print axioms QuadTable.valid603
#print axioms QuadTable.orbit0
#print axioms QuadTable.covered
#print axioms QuadTable.viaRows
#print axioms QuadTable.envelope
#print axioms QuadTable.tight
#print axioms QuadTable.Context.finish
#print axioms QuadTable.localTests
#print axioms QuadBounds.lower29
#print axioms QuadBounds.lower16
#print axioms QuadBounds.lower18
#print axioms QuadBounds.lowerExcept17
#print axioms QuadBounds.exactExcept17
#print axioms QuadBounds.regular15
#print axioms QuadBounds.exact_41_21_4
#print axioms QuadBounds.exact_49_25_4
#print axioms QuadBounds.exact_57_29_4
#print axioms QuadBounds.exact_65_33_4
#print axioms QuadBounds.exact_73_37_4
#check QuadThirty.lower29
#check QuadThirty.lower
#check QuadThirty.exactFamily
#check QuadThirty.exact_33_17_4
#check QuadThirty.exact_41_21_4
#check QuadThirty.exact_49_25_4
#check QuadThirty.exact_57_29_4
#check QuadThirty.exact_65_33_4
#check QuadThirty.exact_73_37_4
#print axioms QuadPeak.different
#print axioms QuadPeak.rigidPeak
#print axioms QuadPeak.light
#print axioms QuadPencil.build
#print axioms QuadHeavy.View.board
#print axioms QuadHeavy.heavy
#print axioms QuadThirty.profiles
#print axioms QuadThirty.lower29
#print axioms QuadThirty.lower
#print axioms QuadThirty.exactFamily
#print axioms QuadThirty.exact_33_17_4
#print axioms QuadThirty.exact_41_21_4
#print axioms QuadThirty.exact_49_25_4
#print axioms QuadThirty.exact_57_29_4
#print axioms QuadThirty.exact_65_33_4
#print axioms QuadThirty.exact_73_37_4
#print axioms QuadThirty.lower_33_17_4
#print axioms QuadThirty.lower_41_21_4
#print axioms QuadThirty.lower_49_25_4
#print axioms QuadThirty.lower_57_29_4
#print axioms QuadThirty.lower_65_33_4
#print axioms QuadThirty.lower_73_37_4

example : ∀ k : ℕ, 16 ≤ k → LowerBound (2*k-1) k 4 30 := QuadThirty.lower
example : ∀ k : ℕ, 10 ≤ k → LowerBound (2*k-1) k 4 29 := QuadThirty.lower29
example : LowerBound 33 17 4 30 ∧ UpperBound 33 17 4 30 := QuadThirty.exact_33_17_4
example : LowerBound 41 21 4 30 ∧ UpperBound 41 21 4 30 := QuadThirty.exact_41_21_4
example : LowerBound 49 25 4 30 ∧ UpperBound 49 25 4 30 := QuadThirty.exact_49_25_4
example : LowerBound 57 29 4 30 ∧ UpperBound 57 29 4 30 := QuadThirty.exact_57_29_4
example : LowerBound 65 33 4 30 ∧ UpperBound 65 33 4 30 := QuadThirty.exact_65_33_4
example : LowerBound 73 37 4 30 ∧ UpperBound 73 37 4 30 := QuadThirty.exact_73_37_4
