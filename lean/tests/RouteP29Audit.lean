import FareyGoldbach.QuantitativeReflectedChowla

/-!
# Route P29 kernel and signature audit

This audit locks the type fingerprint and declaration kind (theorem vs. non-theorem) of
each handwritten public top-level constant. It verifies module ownership and checks the
transitive axiom whitelist (`propext`, `Classical.choice`, `Quot.sound`) for every owned
constant, including private proof helpers and generated constants.
-/

open Lean Elab Command

private def lockedDeclarations : List (String × UInt64 × Bool) := [
  ("FareyGoldbach.QuantitativeReflectedChowla.DirichletSevenEighths", 3944470172, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.Paper29Inputs", 3944470172, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.PerformedBirth", 2900519130, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.Rough", 3277217472, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.WindowInterior", 3297521242, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.WindowParams", 3931117990, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.affine_divisor_mask", 1161528016, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.affine_reflection_reduce", 2152357382, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.assemble_layer_bound", 303047001, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.birthCycleCount", 661788799, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.birthPermutationWeight", 3620758044, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.birthRank", 661788799, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.birthRank_eq_sum_sub_card", 2978774008, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.birth_sign_eq_rank", 1067338391, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.birth_signed_sum_eq_distinct", 800307337, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.birth_signed_sum_on_performed", 2225265099, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.convolutionLayerNorm", 3299353064, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.convolutionNorm", 1115136145, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.convolution_theorem", 445151548, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.cutoffGT", 3587791902, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.cutoffLE", 3587791902, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.divisorLayerEquiv", 4156585531, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.double_birth_rank_fixture", 795166643, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.exists_double_window", 933816895, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.exists_single_window", 2927637215, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.four_symbol_identity", 763701242, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.four_symbol_theorem", 1382172810, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.liouville_reflection_layers", 1181864397, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.logGain", 1202121252, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.mixed_reflection_layers", 2019342742, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.moebius_reflection_layers", 421254424, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.norm_omegaPhase_le_one", 1311650080, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.normalizedWeightedPrimeNorm", 2570800247, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.omegaPhase", 3094125609, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.omegaPhase_expansion", 2338145725, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.onRough", 1533533360, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_odd_even", 2048119775, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_odd_odd", 2445764412, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_union", 3299025624, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.primeDeweightingError", 2570800247, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.primeReflectionNorm", 2570800247, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.prime_reflection_theorem", 1278420337, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.primitiveResidues", 1852264282, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.reflected", 476880809, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.reflectedLayer", 3568765327, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.reflected_sum_layers", 2626662522, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.roughLog", 3194088003, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.roughMangoldt", 3194088003, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.roughMoebius", 3194088003, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.roughOne", 3194088003, false),
  ("FareyGoldbach.QuantitativeReflectedChowla.rough_inverse", 3807364174, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.rough_mangoldt_mul", 3269644950, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.rough_mul", 3386249064, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.rough_vaughan", 3006481789, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.sum_divisor_layers", 808054326, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.totient_divisor_sum", 3706666171, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.triple_birth_rank_fixture", 933339928, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_II_rough", 1845414246, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_II_support", 2705833935, true),
  ("FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_I_support", 119466631, true)
]

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := "FareyGoldbach.QuantitativeReflectedChowla".toName
  let some owner := env.getModuleIdx? target
    | throwError "Missing Paper 29 certificate module"
  let owned := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some owner
  let expected := lockedDeclarations.map fun (raw, _, _) => raw.toName
  let direct := owned.filter fun (name, _) =>
    name.getPrefix == target && !isPrivateName name && !name.isInternal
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
  logInfo m!"P29_LOCKED {actual.length} declarations, {theoremCount} theorems, {owned.length} owned constants"

#check FareyGoldbach.QuantitativeReflectedChowla.DirichletSevenEighths
#print axioms FareyGoldbach.QuantitativeReflectedChowla.DirichletSevenEighths

#check FareyGoldbach.QuantitativeReflectedChowla.Paper29Inputs
#print axioms FareyGoldbach.QuantitativeReflectedChowla.Paper29Inputs

#check FareyGoldbach.QuantitativeReflectedChowla.PerformedBirth
#print axioms FareyGoldbach.QuantitativeReflectedChowla.PerformedBirth

#check FareyGoldbach.QuantitativeReflectedChowla.Rough
#print axioms FareyGoldbach.QuantitativeReflectedChowla.Rough

#check FareyGoldbach.QuantitativeReflectedChowla.WindowInterior
#print axioms FareyGoldbach.QuantitativeReflectedChowla.WindowInterior

#check FareyGoldbach.QuantitativeReflectedChowla.WindowParams
#print axioms FareyGoldbach.QuantitativeReflectedChowla.WindowParams

#check FareyGoldbach.QuantitativeReflectedChowla.affine_divisor_mask
#print axioms FareyGoldbach.QuantitativeReflectedChowla.affine_divisor_mask

#check FareyGoldbach.QuantitativeReflectedChowla.affine_reflection_reduce
#print axioms FareyGoldbach.QuantitativeReflectedChowla.affine_reflection_reduce

#check FareyGoldbach.QuantitativeReflectedChowla.assemble_layer_bound
#print axioms FareyGoldbach.QuantitativeReflectedChowla.assemble_layer_bound

#check FareyGoldbach.QuantitativeReflectedChowla.birthCycleCount
#print axioms FareyGoldbach.QuantitativeReflectedChowla.birthCycleCount

#check FareyGoldbach.QuantitativeReflectedChowla.birthPermutationWeight
#print axioms FareyGoldbach.QuantitativeReflectedChowla.birthPermutationWeight

#check FareyGoldbach.QuantitativeReflectedChowla.birthRank
#print axioms FareyGoldbach.QuantitativeReflectedChowla.birthRank

#check FareyGoldbach.QuantitativeReflectedChowla.birthRank_eq_sum_sub_card
#print axioms FareyGoldbach.QuantitativeReflectedChowla.birthRank_eq_sum_sub_card

#check FareyGoldbach.QuantitativeReflectedChowla.birth_sign_eq_rank
#print axioms FareyGoldbach.QuantitativeReflectedChowla.birth_sign_eq_rank

#check FareyGoldbach.QuantitativeReflectedChowla.birth_signed_sum_eq_distinct
#print axioms FareyGoldbach.QuantitativeReflectedChowla.birth_signed_sum_eq_distinct

#check FareyGoldbach.QuantitativeReflectedChowla.birth_signed_sum_on_performed
#print axioms FareyGoldbach.QuantitativeReflectedChowla.birth_signed_sum_on_performed

#check FareyGoldbach.QuantitativeReflectedChowla.convolutionLayerNorm
#print axioms FareyGoldbach.QuantitativeReflectedChowla.convolutionLayerNorm

#check FareyGoldbach.QuantitativeReflectedChowla.convolutionNorm
#print axioms FareyGoldbach.QuantitativeReflectedChowla.convolutionNorm

#check FareyGoldbach.QuantitativeReflectedChowla.convolution_theorem
#print axioms FareyGoldbach.QuantitativeReflectedChowla.convolution_theorem

#check FareyGoldbach.QuantitativeReflectedChowla.cutoffGT
#print axioms FareyGoldbach.QuantitativeReflectedChowla.cutoffGT

#check FareyGoldbach.QuantitativeReflectedChowla.cutoffLE
#print axioms FareyGoldbach.QuantitativeReflectedChowla.cutoffLE

#check FareyGoldbach.QuantitativeReflectedChowla.divisorLayerEquiv
#print axioms FareyGoldbach.QuantitativeReflectedChowla.divisorLayerEquiv

#check FareyGoldbach.QuantitativeReflectedChowla.double_birth_rank_fixture
#print axioms FareyGoldbach.QuantitativeReflectedChowla.double_birth_rank_fixture

#check FareyGoldbach.QuantitativeReflectedChowla.exists_double_window
#print axioms FareyGoldbach.QuantitativeReflectedChowla.exists_double_window

#check FareyGoldbach.QuantitativeReflectedChowla.exists_single_window
#print axioms FareyGoldbach.QuantitativeReflectedChowla.exists_single_window

#check FareyGoldbach.QuantitativeReflectedChowla.four_symbol_identity
#print axioms FareyGoldbach.QuantitativeReflectedChowla.four_symbol_identity

#check FareyGoldbach.QuantitativeReflectedChowla.four_symbol_theorem
#print axioms FareyGoldbach.QuantitativeReflectedChowla.four_symbol_theorem

#check FareyGoldbach.QuantitativeReflectedChowla.liouville_reflection_layers
#print axioms FareyGoldbach.QuantitativeReflectedChowla.liouville_reflection_layers

#check FareyGoldbach.QuantitativeReflectedChowla.logGain
#print axioms FareyGoldbach.QuantitativeReflectedChowla.logGain

#check FareyGoldbach.QuantitativeReflectedChowla.mixed_reflection_layers
#print axioms FareyGoldbach.QuantitativeReflectedChowla.mixed_reflection_layers

#check FareyGoldbach.QuantitativeReflectedChowla.moebius_reflection_layers
#print axioms FareyGoldbach.QuantitativeReflectedChowla.moebius_reflection_layers

#check FareyGoldbach.QuantitativeReflectedChowla.norm_omegaPhase_le_one
#print axioms FareyGoldbach.QuantitativeReflectedChowla.norm_omegaPhase_le_one

#check FareyGoldbach.QuantitativeReflectedChowla.normalizedWeightedPrimeNorm
#print axioms FareyGoldbach.QuantitativeReflectedChowla.normalizedWeightedPrimeNorm

#check FareyGoldbach.QuantitativeReflectedChowla.omegaPhase
#print axioms FareyGoldbach.QuantitativeReflectedChowla.omegaPhase

#check FareyGoldbach.QuantitativeReflectedChowla.omegaPhase_expansion
#print axioms FareyGoldbach.QuantitativeReflectedChowla.omegaPhase_expansion

#check FareyGoldbach.QuantitativeReflectedChowla.onRough
#print axioms FareyGoldbach.QuantitativeReflectedChowla.onRough

#check FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_odd_even
#print axioms FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_odd_even

#check FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_odd_odd
#print axioms FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_odd_odd

#check FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_union
#print axioms FareyGoldbach.QuantitativeReflectedChowla.parity_completion_count_union

#check FareyGoldbach.QuantitativeReflectedChowla.primeDeweightingError
#print axioms FareyGoldbach.QuantitativeReflectedChowla.primeDeweightingError

#check FareyGoldbach.QuantitativeReflectedChowla.primeReflectionNorm
#print axioms FareyGoldbach.QuantitativeReflectedChowla.primeReflectionNorm

#check FareyGoldbach.QuantitativeReflectedChowla.prime_reflection_theorem
#print axioms FareyGoldbach.QuantitativeReflectedChowla.prime_reflection_theorem

#check FareyGoldbach.QuantitativeReflectedChowla.primitiveResidues
#print axioms FareyGoldbach.QuantitativeReflectedChowla.primitiveResidues

#check FareyGoldbach.QuantitativeReflectedChowla.reflected
#print axioms FareyGoldbach.QuantitativeReflectedChowla.reflected

#check FareyGoldbach.QuantitativeReflectedChowla.reflectedLayer
#print axioms FareyGoldbach.QuantitativeReflectedChowla.reflectedLayer

#check FareyGoldbach.QuantitativeReflectedChowla.reflected_sum_layers
#print axioms FareyGoldbach.QuantitativeReflectedChowla.reflected_sum_layers

#check FareyGoldbach.QuantitativeReflectedChowla.roughLog
#print axioms FareyGoldbach.QuantitativeReflectedChowla.roughLog

#check FareyGoldbach.QuantitativeReflectedChowla.roughMangoldt
#print axioms FareyGoldbach.QuantitativeReflectedChowla.roughMangoldt

#check FareyGoldbach.QuantitativeReflectedChowla.roughMoebius
#print axioms FareyGoldbach.QuantitativeReflectedChowla.roughMoebius

#check FareyGoldbach.QuantitativeReflectedChowla.roughOne
#print axioms FareyGoldbach.QuantitativeReflectedChowla.roughOne

#check FareyGoldbach.QuantitativeReflectedChowla.rough_inverse
#print axioms FareyGoldbach.QuantitativeReflectedChowla.rough_inverse

#check FareyGoldbach.QuantitativeReflectedChowla.rough_mangoldt_mul
#print axioms FareyGoldbach.QuantitativeReflectedChowla.rough_mangoldt_mul

#check FareyGoldbach.QuantitativeReflectedChowla.rough_mul
#print axioms FareyGoldbach.QuantitativeReflectedChowla.rough_mul

#check FareyGoldbach.QuantitativeReflectedChowla.rough_vaughan
#print axioms FareyGoldbach.QuantitativeReflectedChowla.rough_vaughan

#check FareyGoldbach.QuantitativeReflectedChowla.sum_divisor_layers
#print axioms FareyGoldbach.QuantitativeReflectedChowla.sum_divisor_layers

#check FareyGoldbach.QuantitativeReflectedChowla.totient_divisor_sum
#print axioms FareyGoldbach.QuantitativeReflectedChowla.totient_divisor_sum

#check FareyGoldbach.QuantitativeReflectedChowla.triple_birth_rank_fixture
#print axioms FareyGoldbach.QuantitativeReflectedChowla.triple_birth_rank_fixture

#check FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_II_rough
#print axioms FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_II_rough

#check FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_II_support
#print axioms FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_II_support

#check FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_I_support
#print axioms FareyGoldbach.QuantitativeReflectedChowla.vaughan_type_I_support
