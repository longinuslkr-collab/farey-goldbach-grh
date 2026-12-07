import Lean
import FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure

/-!
# Route Q32 kernel and signature audit (Paper 32)

This audit locks the type fingerprint and declaration kind (theorem vs. non-theorem) of
each handwritten public constant in `FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure`.
It verifies module ownership and checks the transitive axiom whitelist (`propext`,
`Classical.choice`, `Quot.sound`) for every owned constant, including private proof
helpers and compiler-generated auxiliaries.
-/

open Lean Elab Command

private def isCompilerAux (name : Name) : Bool :=
  let s := name.toString
  s.endsWith ".recOn" || s.endsWith ".casesOn" || s.endsWith ".noConfusion" ||
  s.endsWith ".noConfusionType" || s.endsWith ".sizeOf_spec" ||
  s.endsWith ".inj" || s.endsWith ".injEq" || s.endsWith ".ctorIdx" ||
  s.endsWith ".toCtorIdx" || s.endsWith ".brecOn" || s.endsWith ".below" ||
  s.endsWith ".binductionOn" || s.endsWith ".eq_1" || s.endsWith ".eq_2" ||
  s.endsWith ".eq_3" || s.endsWith ".eq_def" || s.endsWith ".ctorElim" ||
  s.endsWith ".ctorElimType" || s.endsWith ".elim" || s.endsWith ".ofNat" ||
  s.endsWith ".ofNat_ctorIdx" || (s.splitOn ".brecOn.").length > 1 ||
  (s.splitOn ".match_").length > 1

private def lockedDeclarations : List (String × UInt64 × Bool) := [
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestEdge", 3931117990, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestValue", 3931117990, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestValue.value", 3046238658, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.adjacencyEnergy", 4259782337, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.boundary", 2527224736, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cappedBit", 9906956, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.choose", 9906956, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cutDefect", 2312325699, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cutMass", 2312325699, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cut_energy_formula", 1917916127, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cycle_signatures", 3791779230, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.degreeMass", 4259782337, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edgePowers", 2647329397, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edgeWithLabel", 75406392, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edge_factorization", 1690931424, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evaluateEdges", 2463561320, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evenBit", 722437228, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evenBit_spec", 1319102366, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.forbidden", 2876075056, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.graph_selection_cauchy", 333250337, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.instDecidableEqTestValue", 2638951114, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.instDecidablePrimeLabel", 3406350156, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.invisible_row", 1425942427, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.labels_784_square", 1102550699, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.large_local_avoidance", 1614490098, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.mark", 2155457422, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.markError", 860301984, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.momentBound", 3918299765, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.monochrome", 2527224736, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.no_same_label_triangle_784", 2681902324, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.no_same_label_triangle_784_any_order", 1370843755, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.normalized_cut_bound", 1733994149, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observable_quotient", 786038508, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observe", 402718364, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observe_xor", 3846186329, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.occupied", 2527224736, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parityPower", 901656037, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parity_as_mark", 1902577158, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parity_truncation_error", 2645040880, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.partialBinomial", 3918299765, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.partialBinomial_order", 3929896658, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.phase_cancel", 752139331, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.physical_edge_factorization", 3346575408, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.positive_mark_exists", 1948801567, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.primeLabel", 1379455552, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.primeLabel_spec", 3655083699, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.quadrilateral", 2283394922, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.seven_exponents", 4233436357, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shared_residue_phase", 2909203839, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shift_multiple", 1562330395, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shifts", 94281387, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signature", 2022122611, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signlessEnergy", 4259782337, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signless_identity", 3902133404, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.small_local_avoidance", 2430629463, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.supported_bipartite_bound", 2115669328, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.total", 281773858, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.triangle", 2283394922, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.truncatedMark", 860301984, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.truncated_mark_two_sided", 185287319, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.valuation_cap", 4234644273, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.vertexPowers", 2566578083, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.vertexValue", 3272722310, false),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_cauchy_schwarz", 2667918943, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_positive_proportion", 2833272269, true),
  ("FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_truncated_mark", 3893519179, true)
]

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := "FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure".toName
  let some owner := env.getModuleIdx? target
    | throwError "Missing Paper 32 certificate module"
  let owned := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some owner
  let expected := lockedDeclarations.map fun (raw, _, _) => raw.toName
  let direct := owned.filter fun (name, info) =>
    let keepInfo := match info with | .ctorInfo _ | .recInfo _ => false | _ => true
    target.isPrefixOf name && !isPrivateName name && !name.isInternal && keepInfo && !isCompilerAux name
  let actual := direct.map Prod.fst
  for name in actual do
    unless expected.contains name do
      throwError "Public declaration {name} was omitted from the signature lock"
  for name in expected do
    unless actual.contains name do
      throwError "Locked declaration {name} is absent or has the wrong owner"
  unless expected.length == actual.length do
    throwError "The signature lock contains a duplicate declaration"
  let mut theoremCount : Nat := 0
  for (raw, signature, isTheorem) in lockedDeclarations do
    let name := raw.toName
    let some info := env.find? name
      | throwError "Missing locked declaration {name}"
    unless info.type.hash == signature do
      throwError "Signature changed at {name}: expected {signature}, found {info.type.hash}"
    unless info.isTheorem == isTheorem do
      throwError "Declaration kind changed at {name}"
    if isTheorem then
      theoremCount := theoremCount + 1
  let allowed : List Name := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  for (name, info) in owned do
    if info.isAxiom || (expected.contains name && (info.isUnsafe || info.isPartial)) then
      throwError "Untrusted declaration {name} in the certificate module"
    for premise in ← Lean.collectAxioms name do
      unless allowed.contains premise do
        throwError "Unexpected transitive dependency {premise} in {name}"
  logInfo m!"Q32_LOCKED {actual.length} declarations, {theoremCount} theorems, {owned.length} owned constants"

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestEdge
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestEdge

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestValue
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestValue

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestValue.value
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.TestValue.value

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.adjacencyEnergy
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.adjacencyEnergy

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.boundary
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.boundary

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cappedBit
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cappedBit

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.choose
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.choose

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cutDefect
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cutDefect

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cutMass
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cutMass

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cut_energy_formula
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cut_energy_formula

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cycle_signatures
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.cycle_signatures

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.degreeMass
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.degreeMass

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edgePowers
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edgePowers

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edgeWithLabel
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edgeWithLabel

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edge_factorization
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.edge_factorization

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evaluateEdges
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evaluateEdges

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evenBit
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evenBit

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evenBit_spec
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.evenBit_spec

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.forbidden
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.forbidden

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.graph_selection_cauchy
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.graph_selection_cauchy

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.instDecidableEqTestValue
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.instDecidableEqTestValue

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.instDecidablePrimeLabel
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.instDecidablePrimeLabel

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.invisible_row
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.invisible_row

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.labels_784_square
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.labels_784_square

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.large_local_avoidance
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.large_local_avoidance

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.mark
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.mark

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.markError
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.markError

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.momentBound
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.momentBound

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.monochrome
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.monochrome

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.no_same_label_triangle_784
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.no_same_label_triangle_784

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.no_same_label_triangle_784_any_order
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.no_same_label_triangle_784_any_order

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.normalized_cut_bound
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.normalized_cut_bound

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observable_quotient
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observable_quotient

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observe
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observe

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observe_xor
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.observe_xor

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.occupied
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.occupied

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parityPower
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parityPower

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parity_as_mark
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parity_as_mark

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parity_truncation_error
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.parity_truncation_error

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.partialBinomial
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.partialBinomial

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.partialBinomial_order
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.partialBinomial_order

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.phase_cancel
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.phase_cancel

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.physical_edge_factorization
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.physical_edge_factorization

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.positive_mark_exists
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.positive_mark_exists

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.primeLabel
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.primeLabel

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.primeLabel_spec
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.primeLabel_spec

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.quadrilateral
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.quadrilateral

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.seven_exponents
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.seven_exponents

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shared_residue_phase
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shared_residue_phase

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shift_multiple
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shift_multiple

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shifts
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.shifts

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signature
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signature

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signlessEnergy
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signlessEnergy

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signless_identity
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.signless_identity

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.small_local_avoidance
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.small_local_avoidance

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.supported_bipartite_bound
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.supported_bipartite_bound

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.total
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.total

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.triangle
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.triangle

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.truncatedMark
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.truncatedMark

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.truncated_mark_two_sided
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.truncated_mark_two_sided

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.valuation_cap
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.valuation_cap

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.vertexPowers
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.vertexPowers

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.vertexValue
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.vertexValue

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_cauchy_schwarz
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_cauchy_schwarz

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_positive_proportion
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_positive_proportion

#check FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_truncated_mark
#print axioms FareyGoldbach.ReflectedSquarePackingAndPretentiousClosure.weighted_truncated_mark
