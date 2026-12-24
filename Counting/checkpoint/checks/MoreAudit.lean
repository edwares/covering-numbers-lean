import LeapsInBounds.Proofs.CoveringDesignSeven
import LeapsInBounds.Proofs.CoveringDesignThirteen

open LeapsInBounds.CoveringDesign

example : LowerBound 12 6 3 15 := LeapsInBounds.Proofs.CoveringDesignSeven.lower_12_6_3
#print axioms LeapsInBounds.Proofs.CoveringDesignSeven.lower_12_6_3
example : LowerBound 13 7 3 13 := LeapsInBounds.Proofs.CoveringDesignThirteen.lower_13_7_3
#print axioms LeapsInBounds.Proofs.CoveringDesignThirteen.lower_13_7_3
example : LowerBound 13 7 4 28 := LeapsInBounds.Proofs.CoveringDesignSeven.lower_13_7_4
#print axioms LeapsInBounds.Proofs.CoveringDesignSeven.lower_13_7_4
example : LowerBound 14 7 3 15 := LeapsInBounds.Proofs.CoveringDesignSeven.lower_14_7_3
#print axioms LeapsInBounds.Proofs.CoveringDesignSeven.lower_14_7_3
example : LowerBound 14 8 4 23 := LeapsInBounds.Proofs.CoveringDesignThirteen.lower_14_8_4
#print axioms LeapsInBounds.Proofs.CoveringDesignThirteen.lower_14_8_4
example : LowerBound 14 8 5 49 := LeapsInBounds.Proofs.CoveringDesignSeven.lower_14_8_5
#print axioms LeapsInBounds.Proofs.CoveringDesignSeven.lower_14_8_5
example : LowerBound 15 8 4 29 := LeapsInBounds.Proofs.CoveringDesignSeven.lower_15_8_4
#print axioms LeapsInBounds.Proofs.CoveringDesignSeven.lower_15_8_4
