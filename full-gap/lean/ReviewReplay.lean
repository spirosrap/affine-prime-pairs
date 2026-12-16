import Lean
open Lean

def modules : Array Name := #[`Imports, `Space, `Constant, `Divisors, `Inversion, `Powers, `CRT, `Blocks, `Window, `Deletion, `Rough, `Mass, `Reference, `Reserve, `LowLimit, `Reduction729, `ActualLow]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let extra := args.toArray.map String.toName
  let project := modules ++ extra
  let input ← importModules ((#[`ActualLow] ++ extra).map (fun n => {module := n})) {}
  let mut ext : Array Import := #[]
  for mod in input.header.moduleNames, d in input.header.moduleData do
    let path ← findOLean mod
    IO.println s!"IMPORT\t{mod}\t{path}"
    if mod == `Imports then ext := d.imports
  unless ext.size == 15 do throw <| IO.userError s!"base imports {ext}"
  let base ← importModules ext {}
  for mod in input.header.moduleNames do
    unless project.contains mod || base.header.moduleNames.contains mod do
      throw <| IO.userError s!"unexpected {mod}"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for mod in input.header.moduleNames, d in input.header.moduleData do
    if project.contains mod then
      IO.println s!"MODULE\t{mod}\t{d.constants.size}\t{d.imports}"
      for ci in d.constants do
        let name := ci.name
        if base.contains name then throw <| IO.userError s!"collision {name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom {name}"
        let kind := match ci with
          | .defnInfo _ => "def"
          | .thmInfo _ => "theorem"
          | .opaqueInfo _ => "opaque"
          | _ => "other"
        if ci.isUnsafe || ci.isPartial then
          IO.println s!"EXCLUDED\t{mod}\t{kind}\t{name}"
          skipped := skipped + 1
        else
          IO.println s!"CHECK\t{mod}\t{kind}\t{name}"
          if ci.getUsedConstantsAsSet.contains `sorryAx then
            throw <| IO.userError s!"sorryAx {name}"
        if ci.type.hasMVar then throw <| IO.userError s!"mvar in type {name}"
        if let .thmInfo th := ci then
          if th.value.hasMVar || th.value.hasSorry then throw <| IO.userError s!"bad proof {name}"
        if let .defnInfo dv := ci then
          if dv.value.hasMVar || dv.value.hasSorry then throw <| IO.userError s!"bad definition {name}"
        if ci.isUnsafe || ci.isPartial || kind == "opaque" then throw <| IO.userError s!"unsupported {name}"
        if let some old := cs[name]? then
          match old, ci with
          | .thmInfo prev, .thmInfo next =>
            unless prev.type == next.type && prev.value == next.value do
              throw <| IO.userError s!"duplicate mismatch {name}"
            IO.println s!"DUPLICATE identical theorem and proof {name}"
          | _, _ => throw <| IO.userError s!"conflicting duplicate {name}"
        cs := cs.insert name ci
  for mod in project do
    unless input.header.moduleNames.contains mod do throw <| IO.userError s!"missing module {mod}"
  let out ← Environment.replay cs base
  let mut checked := 0
  let mut st : CollectAxioms.State := {}
  for (n, ci) in cs.toList do
    if !ci.isUnsafe && !ci.isPartial then
      let some c := out.find? n | throw <| IO.userError s!"missing {n}"
      unless c.type == ci.type do throw <| IO.userError s!"changed type {n}"
      if let .thmInfo th := ci then
        let .thmInfo replayed := c | throw <| IO.userError s!"kind changed {n}"
        unless replayed.value == th.value do throw <| IO.userError s!"proof changed {n}"
      st := (((CollectAxioms.collect n).run out).run st).2
      checked := checked + 1
  for ax in st.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throw <| IO.userError s!"unexpected axiom {ax}"
  for (n, ci) in cs.toList do
    for dep in ci.getUsedConstantsAsSet.toList do
      if cs.contains dep then IO.println s!"EDGE\t{n}\t{dep}"
  IO.println s!"PASS kernel replay {checked} of {cs.size}, excluded {skipped}, axiom union {st.axioms}"
