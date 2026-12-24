import Lean
open Lean

-- A single replay across all project modules, statement included, avoiding
-- concurrent per-module loaders. Use a fresh kernel environment over libraries.
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `LeapsInBounds.Proofs.QuadThirty}] {}
  let project := fun n => (`LeapsInBounds).isPrefixOf n
  let trusted := env.header.moduleNames.filter (fun n => !project n)
  let base ← importModules (trusted.map fun m => {module := m}) {}
  unless !(base.header.moduleNames.any project) do throw <| IO.userError "project in base"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut duplicate := 0
  let mut helpers : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if project m then
      IO.println s!"{m} {data.constants.size}"
      count := count+1
      for c in data.constants do
        if c.isUnsafe || c.isPartial then
          unless c.name.toString.endsWith "._unsafe_rec" do
            throw <| IO.userError s!"unexpected {c.name}"
          IO.println s!"compiler helper {c.name} unsafe={c.isUnsafe} partial={c.isPartial}"
          helpers := helpers.insert c.name
          continue
        if let .axiomInfo _ := c then throw <| IO.userError s!"axiom {c.name}"
        if let some prior := cs[c.name]? then
          unless prior.type == c.type do throw <| IO.userError s!"conflict {c.name}"
          duplicate := duplicate+1
        cs := cs.insert c.name c
  unless count == 28 do throw <| IO.userError "missing modules"
  IO.println s!"modules {count}, unique {cs.size}, repeated {duplicate}, library modules {trusted.size}"
  (← IO.getStdout).flush
  unless helpers.toList.length == 5 do throw <| IO.userError "helper count"
  for (n,c) in cs do
    for dep in c.getUsedConstantsAsSet do
      if helpers.contains dep then throw <| IO.userError s!"reference from {n} to {dep}"
  IO.println "No retained declaration refers to these helpers"
  (← IO.getStdout).flush
  let checked ← base.toKernelEnv.replay cs
  for (n,c) in cs do
    let some actual := checked.find? n | throw <| IO.userError s!"missing {n}"
    unless c.type == actual.type do throw <| IO.userError s!"different type {n}"
  IO.println s!"PASS replay and lookup of {cs.size} constants"
