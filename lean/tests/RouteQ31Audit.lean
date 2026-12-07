import Lean
import FareyGoldbach.OddChowlaSinglePrimePhaseTransition

/-!
# Route Q31 kernel and signature audit (Paper 31)

This audit locks the type fingerprint and declaration kind (theorem vs. non-theorem) of
each handwritten public constant in `FareyGoldbach.OddChowlaSinglePrimePhaseTransition`.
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
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk", 2346314239, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.cost", 392340429, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.length", 3986112364, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.natCost", 2367099044, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.adjacentEnds", 4161138928, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanCycleSound", 1393219365, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanNatCycleSound", 873701355, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanNatPathSound", 3545346979, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanPathSound", 807104292, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.cancelNatAddRight", 3286502477, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.coefficient", 1771171851, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.coefficients", 2892518983, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.consecutivePairs", 2764517983, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetCoefficient", 1901972866, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetImplication", 3192218163, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetPositive", 3221265380, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftGapReduction", 2171549427, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftGather", 1580599024, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftLayerBudget", 3702492468, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftTelescope", 96180557, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftTelescopeBound", 2547331414, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftUpper", 449192548, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftWeighted", 1268445779, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftWeightedNumerators", 2760750642, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicCoarse", 2187737134, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGap", 1901972866, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGapFromBudget", 2579714714, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGapPositive", 2720341469, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicOddEnds", 487036999, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicScale", 1901972866, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicUpperFromBudget", 2406653910, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint01248", 3055533063, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint013", 3244149515, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint014", 504398973, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint023", 3304872666, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.evenCalibration", 1120686079, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.fivePointCutoff", 3349260812, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.modelFiveGain", 1515524282, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natAddFour", 3293616766, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natAddMul", 484160190, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natMulAssoc", 32448705, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natSum", 1272646107, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.polynomialProduct", 1661762796, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.primeSevenAblation", 1829604176, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.ratSum", 2029584000, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.separationDensity", 1901972866, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.separationDensityReduction", 4175536531, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.sevenPointCutoff", 3971940219, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.sharedEndpointAblation", 3351677525, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.strideFiveGainExact", 2574389861, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.telescopeWithoutSubtraction", 1863722392, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.threeBelowDyadicModel", 2455788202, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.threePointCutoff", 2108532362, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.triple", 1590092559, false),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.trueFiveCutoff", 2515261205, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.twoPrimeCutoff", 3308934502, true),
  ("FareyGoldbach.OddChowlaSinglePrimePhaseTransition.varianceExponent", 2477060261, true)
]

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := "FareyGoldbach.OddChowlaSinglePrimePhaseTransition".toName
  let some owner := env.getModuleIdx? target
    | throwError "Missing Paper 31 certificate module"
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
  logInfo m!"Q31_LOCKED {actual.length} declarations, {theoremCount} theorems, {owned.length} owned constants"

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.cost
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.cost

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.length
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.length

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.natCost
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.Walk.natCost

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.adjacentEnds
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.adjacentEnds

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanCycleSound
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanCycleSound

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanNatCycleSound
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanNatCycleSound

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanNatPathSound
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanNatPathSound

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanPathSound
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.bellmanPathSound

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.cancelNatAddRight
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.cancelNatAddRight

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.coefficient
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.coefficient

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.coefficients
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.coefficients

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.consecutivePairs
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.consecutivePairs

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetCoefficient
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetCoefficient

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetImplication
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetImplication

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetPositive
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftBudgetPositive

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftGapReduction
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftGapReduction

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftGather
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftGather

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftLayerBudget
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftLayerBudget

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftTelescope
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftTelescope

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftTelescopeBound
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftTelescopeBound

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftUpper
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftUpper

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftWeighted
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftWeighted

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftWeightedNumerators
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.driftWeightedNumerators

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicCoarse
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicCoarse

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGap
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGap

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGapFromBudget
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGapFromBudget

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGapPositive
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicGapPositive

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicOddEnds
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicOddEnds

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicScale
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicScale

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicUpperFromBudget
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.dyadicUpperFromBudget

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint01248
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint01248

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint013
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint013

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint014
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint014

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint023
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.endpoint023

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.evenCalibration
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.evenCalibration

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.fivePointCutoff
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.fivePointCutoff

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.modelFiveGain
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.modelFiveGain

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natAddFour
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natAddFour

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natAddMul
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natAddMul

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natMulAssoc
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natMulAssoc

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natSum
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.natSum

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.polynomialProduct
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.polynomialProduct

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.primeSevenAblation
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.primeSevenAblation

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.ratSum
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.ratSum

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.separationDensity
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.separationDensity

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.separationDensityReduction
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.separationDensityReduction

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.sevenPointCutoff
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.sevenPointCutoff

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.sharedEndpointAblation
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.sharedEndpointAblation

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.strideFiveGainExact
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.strideFiveGainExact

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.telescopeWithoutSubtraction
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.telescopeWithoutSubtraction

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.threeBelowDyadicModel
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.threeBelowDyadicModel

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.threePointCutoff
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.threePointCutoff

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.triple
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.triple

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.trueFiveCutoff
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.trueFiveCutoff

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.twoPrimeCutoff
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.twoPrimeCutoff

#check FareyGoldbach.OddChowlaSinglePrimePhaseTransition.varianceExponent
#print axioms FareyGoldbach.OddChowlaSinglePrimePhaseTransition.varianceExponent
