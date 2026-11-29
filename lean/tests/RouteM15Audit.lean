module

import all FareyGoldbach.ModP2SeesawSupercontraction
meta import Lean

/-! # Paper 15 finite certificate audit -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := `FareyGoldbach.ModP2SeesawSupercontraction
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let theoremConstants := env.constants.toList.filter fun (name, info) =>
    root.isPrefixOf (privateToUserName name) && info.isTheorem
  let declarations := theoremConstants.filter fun (name, _) => !(privateToUserName name).isInternal
  let publicNames := declarations.filter fun (name, _) => !isPrivateName name
  let privateNames := declarations.filter fun (name, _) => isPrivateName name
  if publicNames.isEmpty then
    throwError "Paper 15 has no public theorems to audit."
  let required := [
    Name.str root "shortOperatorBound", Name.str root "weylDecay", Name.str root "shortInverseBound",
    Name.str (Name.str root "Core") "shortHighModel",
    Name.str (Name.str root "Operator") "fourthTraceNorm",
    Name.str (Name.str root "Bruhat") "bigCellSynthesis",
    Name.str (Name.str root "Bruhat") "bigCellExactMass",
    Name.str (Name.str root "Bruhat") "bigCell_isCompression",
    Name.str (Name.str root "Bruhat") "bigCellHighDiag",
    Name.str (Name.str root "Bruhat") "bigCellHighProjection_eq",
    Name.str (Name.str root "Bruhat") "shortHighDistance",
    Name.str (Name.str root "Shear") "lowerCongruenceShear",
    Name.str (Name.str root "Arithmetic") "vonMangoldtCircleIdentity",
    Name.str (Name.str root "Arithmetic") "paper10ThresholdIff"]
  for name in required do
    unless publicNames.any (fun (candidate, _) => candidate == name) do
      throwError m!"Missing Paper 15 theorem {name}."
  for (name, info) in env.constants.toList do
    if root.isPrefixOf (privateToUserName name) && info.isAxiom then
      throwError m!"Paper 15 declares a custom axiom {name}."
  let mut used : List Name := []
  for (name, _) in theoremConstants do
    for premise in (← Lean.collectAxioms name) do
      unless allowed.contains premise do
        throwError m!"{name} depends on an unexpected axiom {premise}."
      unless used.contains premise do
        used := premise :: used
  logInfo m!"Paper 15 axiom audit passed: {publicNames.length} public, \
    {privateNames.length} private theorems."
  logInfo m!"Transitive axioms: {allowed.filter used.contains}"
  let directCount (results : List (Name × ConstantInfo)) :=
    (results.filter fun (name, _) => (privateToUserName name).getPrefix == root).length
  logInfo m!"Supercontraction: {directCount publicNames} public, {directCount privateNames} private."
  for group in ["Core", "Operator", "Bruhat", "Shear", "Arithmetic"] do
    let groupPrefix := Name.str root group
    let count (results : List (Name × ConstantInfo)) :=
      (results.filter fun (name, _) => groupPrefix.isPrefixOf (privateToUserName name)).length
    logInfo m!"{group}: {count publicNames} public, {count privateNames} private."
