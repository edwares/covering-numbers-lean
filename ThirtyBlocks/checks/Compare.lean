import Lean

open Lean
def failAudit {α} (s : String) : IO α := throw (IO.userError s)

-- No embedded project syntax. Read the full private module data and follow
-- references in types AND values, including opaque bodies, without trusting
-- axiom summaries in the compiled files.
def walk (env : Environment) (root : Name) : IO Unit := do
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut axs : NameSet := {}
  let mut valid := 0
  let mut orbit := 0
  while true do
    let x :: xs := todo | break
    todo := xs
    if seen.contains x then continue
    seen := seen.insert x
    let some info := env.find? x | failAudit s!"unresolved {x}"
    if info.isUnsafe || info.isPartial then failAudit s!"unsafe/partial {x}"
    if let .axiomInfo _ := info then
      axs := axs.insert x
      unless [``propext, ``Classical.choice, ``Quot.sound].contains x do
        failAudit s!"axiom {x}"
    if let .thmInfo th := info then
      if th.value.isSorry then failAudit s!"admission {x}"
    if x.toString.startsWith "LeapsInBounds.Proofs.QuadTable.valid" &&
       (x.toString.drop 36).toString.toNat?.isSome then valid := valid+1
    if x.toString.startsWith "LeapsInBounds.Proofs.QuadTable.orbit" &&
       (x.toString.drop 36).toString.toNat?.isSome then orbit := orbit+1
    for y in info.getUsedConstantsAsSet do
      if !seen.contains y then todo := y :: todo
  IO.println s!"{root} closure={seen.toList.length} valid={valid} orbit={orbit} axioms={axs.toList}"

def checkType (e : Environment) (mod n : Name) (expected : Expr) : IO Unit := do
  let some (.thmInfo t) := e.find? n | failAudit s!"missing theorem {n}"
  unless e.getModuleIdxFor? n == e.getModuleIdx? mod && t.levelParams.isEmpty do
    failAudit s!"provenance/levels {n}"
  unless Kernel.isDefEqGuarded e {} t.type expected do failAudit s!"type {n}: {t.type}"
  walk e n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let m := `LeapsInBounds.Proofs.QuadThirty
  let p := `LeapsInBounds.Proofs.QuadPlanes
  let env ← importModules #[{module := `Expected}, {module := m}] {}
  for (a,b) in [(`Referee.covers,`LeapsInBounds.CoveringDesign.IsCovering),
                (`Referee.lo,`LeapsInBounds.CoveringDesign.LowerBound),
                (`Referee.hi,`LeapsInBounds.CoveringDesign.UpperBound)] do
    let some (.defnInfo av) := env.find? a | failAudit s!"missing {a}"
    let some (.defnInfo bv) := env.find? b | failAudit s!"missing {b}"
    unless env.getModuleIdxFor? a == env.getModuleIdx? `Expected &&
           env.getModuleIdxFor? b == env.getModuleIdx? `LeapsInBounds.Statements.CoveringDesign &&
           Kernel.isDefEqGuarded env {} av.type bv.type &&
           Kernel.isDefEqGuarded env {} av.value bv.value do failAudit s!"definition {b}"
    IO.println s!"same type and body {a} {b}"
  for (a,b) in [(`lower,`Referee.want30),(`lower29,`Referee.want29),(`exactFamily,`Referee.wanted)] do
    checkType env m (m ++ a) (mkConst b)
  for (v,k) in [(33,17),(41,21),(49,25),(57,29),(65,33),(73,37)] do
    let l := mkApp4 (mkConst `Referee.lo) (mkNatLit v) (mkNatLit k) (mkNatLit 4) (mkNatLit 30)
    let h := mkApp4 (mkConst `Referee.hi) (mkNatLit v) (mkNatLit k) (mkNatLit 4) (mkNatLit 30)
    if Kernel.isDefEqGuarded env {} l h then failAudit "negative control"
    let suffix := s!"_{v}_{k}_4"
    checkType env m (Name.str m ("lower" ++ suffix)) l
    checkType env p (Name.str p ("upper" ++ suffix)) h
    checkType env m (Name.str m ("exact" ++ suffix)) (mkApp2 (mkConst ``And) l h)
  let mut modules := 0
  let mut count := 0
  let mut generated := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`LeapsInBounds).isPrefixOf mod then
      modules := modules+1
      for info in data.constants do
        count := count+1
        if let .axiomInfo _ := info then failAudit s!"declared axiom {info.name}"
        if info.isUnsafe || info.isPartial then
          generated := generated+1
          IO.println s!"inspect non-safe declaration {info.name}"
  unless modules == 28 do failAudit s!"modules {modules}"
  IO.println s!"PASS {modules} modules {count} declarations, unsafe/partial={generated}, 21 claims, 6 polarity controls"
