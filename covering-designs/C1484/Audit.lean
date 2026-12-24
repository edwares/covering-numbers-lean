module

import Solution
import LeapsInBounds.Proofs.C1484
import Lean.Util.CollectAxioms

open Lean Elab Command

#check covering_14_8_4
#print axioms covering_14_8_4
#print axioms C1484.covering_14_8_4
#print axioms C1484.lower24
#print axioms C1484.leaps_lower24
#print axioms C1484.isCover
#print axioms C1484.blockCount

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in #[``covering_14_8_4, ``C1484.covering_14_8_4, ``C1484.lower24, ``C1484.leaps_lower24,
               ``C1484.isCover, ``C1484.blockCount] do
    for ax in (← Lean.collectAxioms thm) do
      unless allowed.contains ax do
        throwError m!"{thm} depends on unexpected axiom {ax}"
