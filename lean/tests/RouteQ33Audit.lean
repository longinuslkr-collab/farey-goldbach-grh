import Lean
import FareyGoldbach.QuadraticCommonRootP3

/-!
# Route Q33 kernel and signature audit (Paper 33)

This audit locks the type fingerprint and declaration kind (theorem vs. non-theorem) of
each handwritten public constant in `FareyGoldbach.QuadraticCommonRootP3`.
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
  ("FareyGoldbach.QuadraticCommonRootP3.Algebra.negative_pell_unit_lower", 723644760, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Algebra.p3_signed_moment", 2956084596, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Algebra.richert_concavity_kernel", 2703349418, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Algebra.richert_support", 3113769845, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask", 3972626760, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.all", 3560423379, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.all_nodup", 4227531565, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.card", 3905368142, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.compl", 2381481900, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.disjoint", 610734394, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.full", 2990393923, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.get", 920931025, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.mem_all", 3464738850, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.total", 2476281594, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.weight", 3113791292, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.complementary_subsets_exclusive", 3601188315, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.degree", 848468761, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.eligible", 4257515969, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.heavy_subsets_intersect", 3398606772, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.instDecidableEligible", 73641899, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.smallSharpExponents", 3178691119, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.small_degree_sharp", 1962964861, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.small_region_degree_le_six", 3324011473, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.unionSharpExponents", 419936403, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.union_degree_le_ten", 3803989240, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Degree.union_degree_sharp", 4053623316, true),
  ("FareyGoldbach.QuadraticCommonRootP3.L2", 4035929107, false),
  ("FareyGoldbach.QuadraticCommonRootP3.L2_antitone_left", 3020372186, true),
  ("FareyGoldbach.QuadraticCommonRootP3.L2_antitone_right", 4197567709, true),
  ("FareyGoldbach.QuadraticCommonRootP3.L2_ordered", 1071967370, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.F6Lower", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.G2Low", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.GHigh", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.GLow", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals", 3931117990, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.pairUnits", 2860764829, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.scale", 2860764829, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.tripleUnits", 2860764829, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.Y", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.alpha", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.atanhPartial", 3498294262, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.atanhTail", 3498294262, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.b", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.beta", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.bottomUpper", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.certificateLogArguments", 1704485823, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.certificate_logarithm_domain", 2503937812, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.eta", 3498294262, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.firstFive", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.fivePrimitive", 3498294262, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.fiveUpper", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.five_factor_breakpoints", 2486663784, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.fourUpper", 3527006649, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.gHigh", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.gLow", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.gridInput", 1684226751, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.grid_mass_certificate", 2832110165, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.iHigh", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.iLow", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.kappa", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.lastFive", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.local_parameter_certificate", 1789983450, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.logLower", 3498294262, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.logUpper", 3498294262, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.matchingLower", 3527006649, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.matching_constant_certificate", 2656488164, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.matching_constant_of_grid_counts", 3623345657, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.monotonicity_endpoint_certificate", 494031653, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.primitiveLower", 3498294262, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.primitiveUpper", 3498294262, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.richert_endpoint_certificate", 4222178085, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.richert_strong_bridge_certificate", 1887237153, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.s0", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.sCap", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.slope", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.sourceLower", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.source_and_deletion_certificate", 4145043383, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.source_tail_certificate", 3670072249, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.surplus", 3527006649, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.switchFive", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.tailLower", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.tau", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.top", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Ledger.v", 1901972866, false),
  ("FareyGoldbach.QuadraticCommonRootP3.Series.atanh_argument_contraction", 306222917, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Series.finite_atanh_enclosure", 3756919681, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Series.finite_tail_weight_bound", 1279756120, true),
  ("FareyGoldbach.QuadraticCommonRootP3.Series.tailWeight", 3510136819, false),
  ("FareyGoldbach.QuadraticCommonRootP3.certified_log_finite_extension", 4145691338, true),
  ("FareyGoldbach.QuadraticCommonRootP3.certified_pairing_bound", 964544811, true),
  ("FareyGoldbach.QuadraticCommonRootP3.pairing_minimax", 1667579593, true),
  ("FareyGoldbach.QuadraticCommonRootP3.split_weight_scaled", 1442471610, true),
  ("FareyGoldbach.QuadraticCommonRootP3.split_weight_sum", 1449450984, true)
]

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := "FareyGoldbach.QuadraticCommonRootP3".toName
  let some owner := env.getModuleIdx? target
    | throwError "Missing Paper 33 certificate module"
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
  logInfo m!"Q33_LOCKED {actual.length} declarations, {theoremCount} theorems, {owned.length} owned constants"

#check FareyGoldbach.QuadraticCommonRootP3.Algebra.negative_pell_unit_lower
#print axioms FareyGoldbach.QuadraticCommonRootP3.Algebra.negative_pell_unit_lower

#check FareyGoldbach.QuadraticCommonRootP3.Algebra.p3_signed_moment
#print axioms FareyGoldbach.QuadraticCommonRootP3.Algebra.p3_signed_moment

#check FareyGoldbach.QuadraticCommonRootP3.Algebra.richert_concavity_kernel
#print axioms FareyGoldbach.QuadraticCommonRootP3.Algebra.richert_concavity_kernel

#check FareyGoldbach.QuadraticCommonRootP3.Algebra.richert_support
#print axioms FareyGoldbach.QuadraticCommonRootP3.Algebra.richert_support

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.all
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.all

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.all_nodup
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.all_nodup

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.card
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.card

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.compl
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.compl

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.disjoint
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.disjoint

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.full
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.full

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.get
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.get

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.mem_all
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.mem_all

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.total
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.total

#check FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.weight
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.Mask.weight

#check FareyGoldbach.QuadraticCommonRootP3.Degree.complementary_subsets_exclusive
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.complementary_subsets_exclusive

#check FareyGoldbach.QuadraticCommonRootP3.Degree.degree
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.degree

#check FareyGoldbach.QuadraticCommonRootP3.Degree.eligible
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.eligible

#check FareyGoldbach.QuadraticCommonRootP3.Degree.heavy_subsets_intersect
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.heavy_subsets_intersect

#check FareyGoldbach.QuadraticCommonRootP3.Degree.instDecidableEligible
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.instDecidableEligible

#check FareyGoldbach.QuadraticCommonRootP3.Degree.smallSharpExponents
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.smallSharpExponents

#check FareyGoldbach.QuadraticCommonRootP3.Degree.small_degree_sharp
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.small_degree_sharp

#check FareyGoldbach.QuadraticCommonRootP3.Degree.small_region_degree_le_six
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.small_region_degree_le_six

#check FareyGoldbach.QuadraticCommonRootP3.Degree.unionSharpExponents
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.unionSharpExponents

#check FareyGoldbach.QuadraticCommonRootP3.Degree.union_degree_le_ten
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.union_degree_le_ten

#check FareyGoldbach.QuadraticCommonRootP3.Degree.union_degree_sharp
#print axioms FareyGoldbach.QuadraticCommonRootP3.Degree.union_degree_sharp

#check FareyGoldbach.QuadraticCommonRootP3.L2
#print axioms FareyGoldbach.QuadraticCommonRootP3.L2

#check FareyGoldbach.QuadraticCommonRootP3.L2_antitone_left
#print axioms FareyGoldbach.QuadraticCommonRootP3.L2_antitone_left

#check FareyGoldbach.QuadraticCommonRootP3.L2_antitone_right
#print axioms FareyGoldbach.QuadraticCommonRootP3.L2_antitone_right

#check FareyGoldbach.QuadraticCommonRootP3.L2_ordered
#print axioms FareyGoldbach.QuadraticCommonRootP3.L2_ordered

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.F6Lower
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.F6Lower

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.G2Low
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.G2Low

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.GHigh
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.GHigh

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.GLow
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.GLow

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.pairUnits
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.pairUnits

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.scale
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.scale

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.tripleUnits
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.GridTotals.tripleUnits

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.Y
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.Y

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.alpha
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.alpha

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.atanhPartial
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.atanhPartial

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.atanhTail
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.atanhTail

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.b
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.b

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.beta
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.beta

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.bottomUpper
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.bottomUpper

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.certificateLogArguments
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.certificateLogArguments

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.certificate_logarithm_domain
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.certificate_logarithm_domain

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.eta
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.eta

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.firstFive
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.firstFive

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.fivePrimitive
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.fivePrimitive

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.fiveUpper
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.fiveUpper

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.five_factor_breakpoints
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.five_factor_breakpoints

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.fourUpper
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.fourUpper

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.gHigh
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.gHigh

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.gLow
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.gLow

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.gridInput
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.gridInput

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.grid_mass_certificate
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.grid_mass_certificate

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.iHigh
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.iHigh

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.iLow
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.iLow

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.kappa
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.kappa

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.lastFive
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.lastFive

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.local_parameter_certificate
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.local_parameter_certificate

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.logLower
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.logLower

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.logUpper
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.logUpper

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.matchingLower
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.matchingLower

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.matching_constant_certificate
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.matching_constant_certificate

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.matching_constant_of_grid_counts
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.matching_constant_of_grid_counts

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.monotonicity_endpoint_certificate
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.monotonicity_endpoint_certificate

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.primitiveLower
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.primitiveLower

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.primitiveUpper
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.primitiveUpper

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.richert_endpoint_certificate
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.richert_endpoint_certificate

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.richert_strong_bridge_certificate
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.richert_strong_bridge_certificate

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.s0
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.s0

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.sCap
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.sCap

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.slope
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.slope

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.sourceLower
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.sourceLower

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.source_and_deletion_certificate
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.source_and_deletion_certificate

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.source_tail_certificate
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.source_tail_certificate

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.surplus
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.surplus

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.switchFive
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.switchFive

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.tailLower
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.tailLower

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.tau
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.tau

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.top
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.top

#check FareyGoldbach.QuadraticCommonRootP3.Ledger.v
#print axioms FareyGoldbach.QuadraticCommonRootP3.Ledger.v

#check FareyGoldbach.QuadraticCommonRootP3.Series.atanh_argument_contraction
#print axioms FareyGoldbach.QuadraticCommonRootP3.Series.atanh_argument_contraction

#check FareyGoldbach.QuadraticCommonRootP3.Series.finite_atanh_enclosure
#print axioms FareyGoldbach.QuadraticCommonRootP3.Series.finite_atanh_enclosure

#check FareyGoldbach.QuadraticCommonRootP3.Series.finite_tail_weight_bound
#print axioms FareyGoldbach.QuadraticCommonRootP3.Series.finite_tail_weight_bound

#check FareyGoldbach.QuadraticCommonRootP3.Series.tailWeight
#print axioms FareyGoldbach.QuadraticCommonRootP3.Series.tailWeight

#check FareyGoldbach.QuadraticCommonRootP3.certified_log_finite_extension
#print axioms FareyGoldbach.QuadraticCommonRootP3.certified_log_finite_extension

#check FareyGoldbach.QuadraticCommonRootP3.certified_pairing_bound
#print axioms FareyGoldbach.QuadraticCommonRootP3.certified_pairing_bound

#check FareyGoldbach.QuadraticCommonRootP3.pairing_minimax
#print axioms FareyGoldbach.QuadraticCommonRootP3.pairing_minimax

#check FareyGoldbach.QuadraticCommonRootP3.split_weight_scaled
#print axioms FareyGoldbach.QuadraticCommonRootP3.split_weight_scaled

#check FareyGoldbach.QuadraticCommonRootP3.split_weight_sum
#print axioms FareyGoldbach.QuadraticCommonRootP3.split_weight_sum
