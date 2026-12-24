module
import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

#check covering_17_9_4
#print axioms covering_17_9_4
#print axioms C1794.exact_value

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in #[``covering_17_9_4, ``C1794.lower28, ``C1794.upper28] do
    for ax in (← Lean.collectAxioms thm) do
      unless allowed.contains ax do
        throwError m!"{thm} depends on unexpected axiom {ax}"
