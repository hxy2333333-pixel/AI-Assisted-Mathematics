import F7A
import Lean

open Lean in
#eval show MetaM Unit from do
  let e ← getEnv
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  let mut mods : Std.HashSet Name := {}
  let mut failed : Nat := 0
  for (n,c) in e.constants.map₁.toList do
    if let some j := e.getModuleIdxFor? n then
      let m := e.header.moduleNames[j.toNat]!
      if m.getRoot == `F7A then
        decls := decls + 1
        mods := mods.insert m
        if let .thmInfo _ := c then proofs := proofs + 1
        let mut extras := (← Lean.collectAxioms n).filter (fun a =>
          a != ``propext && a != ``Classical.choice && a != ``Quot.sound)
        if let .axiomInfo _ := c then
          if !extras.contains n then extras := extras.push n
        if !extras.isEmpty then
          failed := failed + 1
          IO.println s!"INVALID {m} {n} {extras}"
  IO.println s!"F7A-TOTAL modules={mods.size} declarations={decls} kernel_theorems={proofs} invalid={failed}"
  if failed > 0 || decls < 350 || mods.size < 10 then
    throwError "Unexpected closure audit coverage or forbidden axioms"
