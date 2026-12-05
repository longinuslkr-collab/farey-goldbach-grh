import FareyGoldbach.SubexponentialChowlaBV

/-!
# Route P28 kernel and signature audit

This audit locks the type and declaration kind of each handwritten public top-level
constant. It checks module ownership and the complete transitive dependency whitelist
for every owned constant, including private proof helpers and generated constants.
-/

open Lean Elab Command

private def lockedDeclarations : List (String × UInt64 × Bool) := [
  ("FareyGoldbach.SubexponentialChowlaBV.ParetoParams", 3931117990, false),
  ("FareyGoldbach.SubexponentialChowlaBV.ParetoInterior", 462762592, false),
  ("FareyGoldbach.SubexponentialChowlaBV.paretoAllocation", 1799591874, false),
  ("FareyGoldbach.SubexponentialChowlaBV.paretoAllocation_margins", 3930042988, true),
  ("FareyGoldbach.SubexponentialChowlaBV.paretoAllocation_interior", 2845310562, true),
  ("FareyGoldbach.SubexponentialChowlaBV.exists_paretoAllocation", 289723975, true),
  ("FareyGoldbach.SubexponentialChowlaBV.dyadic_cutoff_rescale", 1300873815, true),
  ("FareyGoldbach.SubexponentialChowlaBV.nondegenerateResidues", 1852264282, false),
  ("FareyGoldbach.SubexponentialChowlaBV.chowlaResidueSum", 2726874488, false),
  ("FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate", 188913401, false),
  ("FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_attained", 1601908099, true),
  ("FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_split", 1137780713, true),
  ("FareyGoldbach.SubexponentialChowlaBV.dyadicSlice", 1748655233, false),
  ("FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_dyadic_le", 317839737, true),
  ("FareyGoldbach.SubexponentialChowlaBV.sum_worstNondegenerate_dyadic_le", 1568343146, true),
  ("FareyGoldbach.SubexponentialChowlaBV.shearSecondRow", 3116629702, false),
  ("FareyGoldbach.SubexponentialChowlaBV.shear_preserves_det", 2035460016, true),
  ("FareyGoldbach.SubexponentialChowlaBV.existsUnique_shear_of_det_eq", 2994302751, true),
  ("FareyGoldbach.SubexponentialChowlaBV.cStar", 698923241, false),
  ("FareyGoldbach.SubexponentialChowlaBV.sum_shear_cStar_eq_zero", 2813682863, true),
  ("FareyGoldbach.SubexponentialChowlaBV.sum_shear_abs_cStar_le", 354981045, true),
  ("FareyGoldbach.SubexponentialChowlaBV.mean_shear_abs_cStar_le", 1248140968, true),
  ("FareyGoldbach.SubexponentialChowlaBV.fixed_column_linear_congruence", 2534665315, true),
  ("FareyGoldbach.SubexponentialChowlaBV.forward_fixed_column", 3709958862, true),
  ("FareyGoldbach.SubexponentialChowlaBV.backward_fixed_column", 541049318, true),
  ("FareyGoldbach.SubexponentialChowlaBV.nondegenerate_residue_iff", 2912408936, true),
  ("FareyGoldbach.SubexponentialChowlaBV.nondegenerate_nat_residue_iff", 2770443667, true),
  ("FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_cofactor", 3167041534, true),
  ("FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_no_distinct_labels", 2705682969, true),
  ("FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_coprime_labels_eq_one", 1723666722, true),
  ("FareyGoldbach.SubexponentialChowlaBV.random_bipartition_offdiag_identity", 4053247861, true),
  ("FareyGoldbach.SubexponentialChowlaBV.matrix_gram_quadratic_le", 4045806819, true),
  ("FareyGoldbach.SubexponentialChowlaBV.matrix_schur_bound", 3757601110, true),
  ("FareyGoldbach.SubexponentialChowlaBV.halfOpen_shell_intersects_iff", 4061556648, true),
  ("FareyGoldbach.SubexponentialChowlaBV.dyadic_shell_meets_at_most_two_bands", 837901507, true),
  ("FareyGoldbach.SubexponentialChowlaBV.sum_grouped_by_label", 2346019209, true),
  ("FareyGoldbach.SubexponentialChowlaBV.product_label_tests_eq_product_image", 1174679895, true),
  ("FareyGoldbach.SubexponentialChowlaBV.fourth_power_ordered_expansion", 1364143912, true),
  ("FareyGoldbach.SubexponentialChowlaBV.generalizedDivisorCount", 9906956, false),
  ("FareyGoldbach.SubexponentialChowlaBV.tau_five_grouping_eq", 252260616, true),
  ("FareyGoldbach.SubexponentialChowlaBV.prime_tau_five_grouping_le", 3436004946, true),
  ("FareyGoldbach.SubexponentialChowlaBV.subexpPrimeModuli", 2988665316, false),
  ("FareyGoldbach.SubexponentialChowlaBV.mem_subexpPrimeModuli", 2609215356, true),
  ("FareyGoldbach.SubexponentialChowlaBV.primeModulusChowlaBV", 3210013240, false),
  ("FareyGoldbach.SubexponentialChowlaBV.dyadicLogBudget", 1115204333, false),
  ("FareyGoldbach.SubexponentialChowlaBV.SubexpChowlaBVAnalyticInputs", 2148280274, false),
  ("FareyGoldbach.SubexponentialChowlaBV.prime_chowla_bv_at_allocated_saving", 1040565601, true),
  ("FareyGoldbach.SubexponentialChowlaBV.subexponential_prime_chowla_bv_of_inputs", 1009412705, true),
  ("FareyGoldbach.SubexponentialChowlaBV.sqrt_log_prime_chowla_bv_of_inputs", 4279803859, true)
]

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := "FareyGoldbach.SubexponentialChowlaBV".toName
  let some owner := env.getModuleIdx? target
    | throwError "Missing Paper 28 certificate module"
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
  logInfo m!"P28_LOCKED {actual.length} declarations, {theoremCount} theorems, {owned.length} owned constants"

#check FareyGoldbach.SubexponentialChowlaBV.ParetoParams
#print axioms FareyGoldbach.SubexponentialChowlaBV.ParetoParams

#check FareyGoldbach.SubexponentialChowlaBV.ParetoInterior
#print axioms FareyGoldbach.SubexponentialChowlaBV.ParetoInterior

#check FareyGoldbach.SubexponentialChowlaBV.paretoAllocation
#print axioms FareyGoldbach.SubexponentialChowlaBV.paretoAllocation

#check FareyGoldbach.SubexponentialChowlaBV.paretoAllocation_margins
#print axioms FareyGoldbach.SubexponentialChowlaBV.paretoAllocation_margins

#check FareyGoldbach.SubexponentialChowlaBV.paretoAllocation_interior
#print axioms FareyGoldbach.SubexponentialChowlaBV.paretoAllocation_interior

#check FareyGoldbach.SubexponentialChowlaBV.exists_paretoAllocation
#print axioms FareyGoldbach.SubexponentialChowlaBV.exists_paretoAllocation

#check FareyGoldbach.SubexponentialChowlaBV.dyadic_cutoff_rescale
#print axioms FareyGoldbach.SubexponentialChowlaBV.dyadic_cutoff_rescale

#check FareyGoldbach.SubexponentialChowlaBV.nondegenerateResidues
#print axioms FareyGoldbach.SubexponentialChowlaBV.nondegenerateResidues

#check FareyGoldbach.SubexponentialChowlaBV.chowlaResidueSum
#print axioms FareyGoldbach.SubexponentialChowlaBV.chowlaResidueSum

#check FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate
#print axioms FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate

#check FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_attained
#print axioms FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_attained

#check FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_split
#print axioms FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_split

#check FareyGoldbach.SubexponentialChowlaBV.dyadicSlice
#print axioms FareyGoldbach.SubexponentialChowlaBV.dyadicSlice

#check FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_dyadic_le
#print axioms FareyGoldbach.SubexponentialChowlaBV.worstNondegenerate_dyadic_le

#check FareyGoldbach.SubexponentialChowlaBV.sum_worstNondegenerate_dyadic_le
#print axioms FareyGoldbach.SubexponentialChowlaBV.sum_worstNondegenerate_dyadic_le

#check FareyGoldbach.SubexponentialChowlaBV.shearSecondRow
#print axioms FareyGoldbach.SubexponentialChowlaBV.shearSecondRow

#check FareyGoldbach.SubexponentialChowlaBV.shear_preserves_det
#print axioms FareyGoldbach.SubexponentialChowlaBV.shear_preserves_det

#check FareyGoldbach.SubexponentialChowlaBV.existsUnique_shear_of_det_eq
#print axioms FareyGoldbach.SubexponentialChowlaBV.existsUnique_shear_of_det_eq

#check FareyGoldbach.SubexponentialChowlaBV.cStar
#print axioms FareyGoldbach.SubexponentialChowlaBV.cStar

#check FareyGoldbach.SubexponentialChowlaBV.sum_shear_cStar_eq_zero
#print axioms FareyGoldbach.SubexponentialChowlaBV.sum_shear_cStar_eq_zero

#check FareyGoldbach.SubexponentialChowlaBV.sum_shear_abs_cStar_le
#print axioms FareyGoldbach.SubexponentialChowlaBV.sum_shear_abs_cStar_le

#check FareyGoldbach.SubexponentialChowlaBV.mean_shear_abs_cStar_le
#print axioms FareyGoldbach.SubexponentialChowlaBV.mean_shear_abs_cStar_le

#check FareyGoldbach.SubexponentialChowlaBV.fixed_column_linear_congruence
#print axioms FareyGoldbach.SubexponentialChowlaBV.fixed_column_linear_congruence

#check FareyGoldbach.SubexponentialChowlaBV.forward_fixed_column
#print axioms FareyGoldbach.SubexponentialChowlaBV.forward_fixed_column

#check FareyGoldbach.SubexponentialChowlaBV.backward_fixed_column
#print axioms FareyGoldbach.SubexponentialChowlaBV.backward_fixed_column

#check FareyGoldbach.SubexponentialChowlaBV.nondegenerate_residue_iff
#print axioms FareyGoldbach.SubexponentialChowlaBV.nondegenerate_residue_iff

#check FareyGoldbach.SubexponentialChowlaBV.nondegenerate_nat_residue_iff
#print axioms FareyGoldbach.SubexponentialChowlaBV.nondegenerate_nat_residue_iff

#check FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_cofactor
#print axioms FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_cofactor

#check FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_no_distinct_labels
#print axioms FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_no_distinct_labels

#check FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_coprime_labels_eq_one
#print axioms FareyGoldbach.SubexponentialChowlaBV.same_outer_prime_coprime_labels_eq_one

#check FareyGoldbach.SubexponentialChowlaBV.random_bipartition_offdiag_identity
#print axioms FareyGoldbach.SubexponentialChowlaBV.random_bipartition_offdiag_identity

#check FareyGoldbach.SubexponentialChowlaBV.matrix_gram_quadratic_le
#print axioms FareyGoldbach.SubexponentialChowlaBV.matrix_gram_quadratic_le

#check FareyGoldbach.SubexponentialChowlaBV.matrix_schur_bound
#print axioms FareyGoldbach.SubexponentialChowlaBV.matrix_schur_bound

#check FareyGoldbach.SubexponentialChowlaBV.halfOpen_shell_intersects_iff
#print axioms FareyGoldbach.SubexponentialChowlaBV.halfOpen_shell_intersects_iff

#check FareyGoldbach.SubexponentialChowlaBV.dyadic_shell_meets_at_most_two_bands
#print axioms FareyGoldbach.SubexponentialChowlaBV.dyadic_shell_meets_at_most_two_bands

#check FareyGoldbach.SubexponentialChowlaBV.sum_grouped_by_label
#print axioms FareyGoldbach.SubexponentialChowlaBV.sum_grouped_by_label

#check FareyGoldbach.SubexponentialChowlaBV.product_label_tests_eq_product_image
#print axioms FareyGoldbach.SubexponentialChowlaBV.product_label_tests_eq_product_image

#check FareyGoldbach.SubexponentialChowlaBV.fourth_power_ordered_expansion
#print axioms FareyGoldbach.SubexponentialChowlaBV.fourth_power_ordered_expansion

#check FareyGoldbach.SubexponentialChowlaBV.generalizedDivisorCount
#print axioms FareyGoldbach.SubexponentialChowlaBV.generalizedDivisorCount

#check FareyGoldbach.SubexponentialChowlaBV.tau_five_grouping_eq
#print axioms FareyGoldbach.SubexponentialChowlaBV.tau_five_grouping_eq

#check FareyGoldbach.SubexponentialChowlaBV.prime_tau_five_grouping_le
#print axioms FareyGoldbach.SubexponentialChowlaBV.prime_tau_five_grouping_le

#check FareyGoldbach.SubexponentialChowlaBV.subexpPrimeModuli
#print axioms FareyGoldbach.SubexponentialChowlaBV.subexpPrimeModuli

#check FareyGoldbach.SubexponentialChowlaBV.mem_subexpPrimeModuli
#print axioms FareyGoldbach.SubexponentialChowlaBV.mem_subexpPrimeModuli

#check FareyGoldbach.SubexponentialChowlaBV.primeModulusChowlaBV
#print axioms FareyGoldbach.SubexponentialChowlaBV.primeModulusChowlaBV

#check FareyGoldbach.SubexponentialChowlaBV.dyadicLogBudget
#print axioms FareyGoldbach.SubexponentialChowlaBV.dyadicLogBudget

#check FareyGoldbach.SubexponentialChowlaBV.SubexpChowlaBVAnalyticInputs
#print axioms FareyGoldbach.SubexponentialChowlaBV.SubexpChowlaBVAnalyticInputs

#check FareyGoldbach.SubexponentialChowlaBV.prime_chowla_bv_at_allocated_saving
#print axioms FareyGoldbach.SubexponentialChowlaBV.prime_chowla_bv_at_allocated_saving

#check FareyGoldbach.SubexponentialChowlaBV.subexponential_prime_chowla_bv_of_inputs
#print axioms FareyGoldbach.SubexponentialChowlaBV.subexponential_prime_chowla_bv_of_inputs

#check FareyGoldbach.SubexponentialChowlaBV.sqrt_log_prime_chowla_bv_of_inputs
#print axioms FareyGoldbach.SubexponentialChowlaBV.sqrt_log_prime_chowla_bv_of_inputs
