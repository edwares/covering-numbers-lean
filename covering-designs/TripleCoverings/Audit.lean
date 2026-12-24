import TripleCover
import Lean.Util.CollectAxioms

/- The public statement uses only finite sets, cardinalities and inclusion.
Keep its type here so a change to either quantifier breaks the audit. -/
example (k : ℕ) (hk : 7 ≤ k) :
    (∀ B : Finset (Finset (Fin (2*k-1))), (∀ b ∈ B, b.card = k) →
       (∀ T : Finset (Fin (2*k-1)), T.card = 3 → ∃ b ∈ B, T ⊆ b) →
       (if k ≤ 9 then 13 else 14) ≤ B.card) ∧
    (∃ B : Finset (Finset (Fin (2*k-1))), (∀ b ∈ B, b.card = k) ∧
       (∀ T : Finset (Fin (2*k-1)), T.card = 3 → ∃ b ∈ B, T ⊆ b) ∧
       B.card = (if k ≤ 9 then 13 else 14)) :=
  TripleCover.covering_triples k hk

open Lean

/- Check every visible declaration originating in the project. -/
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut num : Nat := 0
  let mut thms : Nat := 0
  let mut mods : NameSet := {}
  let mut allAxs : NameSet := {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`TripleCover).isPrefixOf mod do continue
    num := num + 1
    mods := mods.insert mod
    if let .thmInfo _ := ci then thms := thms + 1
    for ax in ← Lean.collectAxioms name do
      allAxs := allAxs.insert ax
      unless allowed.contains ax do throwError "{name} depends on unexpected axiom {ax}"
  unless decide (num > 800) && decide (thms > 800) && mods.toList.length == 40 do
    throwError "Incomplete import or audit: {num} declarations, {thms} theorems, {mods.toList.length} modules"
  logInfo m!"Checked {num} visible declarations including {thms} theorems across {mods.toList.length} project modules"
  logInfo m!"Axioms used: {allAxs.toList}"
