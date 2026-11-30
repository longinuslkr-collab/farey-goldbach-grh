module

import all FareyGoldbach.OneSidedMoebiusMoment
meta import Lean

open Lean Elab Command

-- Check every declaration owned by the imported module, including private declarations.
run_cmd do
  let env := (← getEnv).setExporting false
  let target := `FareyGoldbach.OneSidedMoebiusMoment
  let some moduleIndex := env.getModuleIdx? target
    | throwError "Certificate module was not imported"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  let mut audited : Nat := 0
  let mut publicTheorems : Nat := 0
  let mut privateTheorems : Nat := 0
  for (name, info) in env.constants.toList do
    if env.getModuleIdxFor? name != some moduleIndex then
      continue
    audited := audited + 1
    match info with
    | .axiomInfo _ => throwError "Unproved declaration in the certificate module: {name}"
    | .thmInfo _ =>
      if isPrivateName name then
        privateTheorems := privateTheorems + 1
      else
        publicTheorems := publicTheorems + 1
    | _ => pure ()
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} transitively depends on forbidden {dependency}"
      unless seen.contains dependency do
        seen := seen.push dependency
  unless audited > 0 ∧ publicTheorems > 0 do
    throwError "The audit did not find the certificate declarations"
  unless allowed.all (fun n => seen.contains n) do
    throwError "Unexpected aggregate dependencies: {seen.toList}"
  logInfo m!"Audited {audited} module declarations ({publicTheorems} public theorems, {privateTheorems} private theorems)"
  logInfo m!"Transitive axioms: {allowed.toList}"
