import FareyGoldbach.QuantitativeOddChowlaScales

/-!
# Route P27 signature and dependency audit

The expected types are pinned using Lean 4.36's structural expression hash.
The audit also invokes the ordinary declaration and dependency print commands
from the same table, so every checked theorem receives a compiler diagnostic.
-/

open Lean Elab Command

private def lockedDeclarations : List (String × UInt64 × Bool) := [
  ("FareyGoldbach.QuantitativeOddChowlaScales.moebius_prime_mul", 89994161, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.liouville_prime_mul", 1157337932, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.odd_product_neg", 2581208004, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.liouville_odd_dilation", 941657173, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.moebius_odd_dilation", 3223858215, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.shifted_multiples_card", 1842043296, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.shifted_multiples_card_le", 608346397, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.square_factor_exception_card_le", 50557055, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.scale_integral_translate", 1093529405, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.shifted_window_symmDiff_subset", 470511669, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.shifted_window_symmDiff_volume", 3677296681, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.shifted_window_integral_error", 3430361341, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.opposite_dilation_pointwise", 2071814536, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.opposite_dilation_integral", 3324274423, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.sum_completeBlocks", 1701078518, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.sum_sub_completeBlocks", 1017663226, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.abs_sum_sub_completeBlocks_le", 2425303914, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.wholeBlock_iff_rightEndpoint", 4241127250, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.wholeBlock_iff_lowerThreshold", 128827430, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.abs_interval_sum_le_two_prefixes", 512378756, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.localGowers_abel_identity", 2576712615, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.abs_weighted_sum_le_of_prefixes", 2017800736, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.sum_cutoff_by_stride", 2700097385, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.sum_completeBlocks_swap", 1517101153, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.abs_reciprocal_weighted_sum_le", 1242309238, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.abs_reciprocal_log_weighted_sum_le", 816475047, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.realBoxMoment", 942356513, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.pow_expect_mul_prod_le_realBoxMoment", 1429700614, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.realBoxMoment_eq_vertices", 1491613603, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.localGowersCubeMoment", 996913114, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.realBoxMoment_sum_eq_localGowersCubeMoment", 1308908791, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.localGowers_affine_coordinate_bound", 1261734359, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.expect_two_linear_forms", 1844361953, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.localGowers_cyclic_linear_forms_bound", 1710077392, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.abs_cyclic_linear_forms_le_of_gowers", 278759469, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.supported_cube_vertex_no_wrap", 4106694205, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.UniformGood", 621351972, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.UpperDrift", 621351972, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.LowerDrift", 621351972, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.tendsto_zero_of_upperDrift", 1357778302, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.tendsto_zero_of_lowerDrift", 1935343696, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.one_sided_drift_iff", 2859375749, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.one_sided_drift_limits_iff", 2277192499, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.normalizedPartialSum", 4184213990, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.normalizedPartialSum_integer_scale_modulus", 3764438699, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.two_mul_one_sub_exp_neg_le", 3881172452, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.normalizedPartialSum_real_scale_modulus", 784568664, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.bad_scale_card_mul_le_integral", 3125092273, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.dyadic_bad_card_sq_le_integral", 1665119690, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.UniformWindowSmall", 4254974927, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.abs_normalizedPartialSum_le_one", 1584783743, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.intervalIntegrable_abs_log_partial_sum", 350708090, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformWindowSmall_of_rate", 1939800226, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformGood_of_uniformWindowSmall", 482731245, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.normalized_dyadic_drift_limits_iff", 3080438169, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.normalized_full_scale_drift_iff", 3003393228, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.dyadic_bad_card_of_window_bound", 4189655672, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass", 3848491037, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass_nonneg", 569371756, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass_sum_one", 3911429843, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass_comp_source", 1494601468, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass_comp_target", 1702717968, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteShannon", 491430820, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteShannon_comp_source", 3826024719, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteShannon_comp_target", 4183517632, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalEntropy", 3150146958, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalEntropy_stride", 2862452364, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteResidueVector", 3247874938, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteResidueVector_translate", 36390126, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteEntropy_telescope", 2414427020, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteEntropy_telescope_bound", 1374858712, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteRelativeEntropy", 123666630, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteHellinger_le_relativeEntropy", 3995802591, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finitePinsker_boundedObservable", 2133312611, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finitePrimeBudget_weighted", 3108139496, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass_expectation", 138704219, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass_project", 2100541199, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass_projection_mass", 1495499475, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.uniformFiberMass_le_projection", 2502981871, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation", 4089789494, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation_chain", 3574519309, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteEntropy_stride_split", 495929488, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteCRT_pair_uniform", 2657734851, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteStrideBlock", 3961625268, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteStrideBlock_left", 3493609785, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteStrideBlock_right", 2055875881, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalProductMass", 1733162496, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalProductMass_nonnegative", 4177726712, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalProductMass_sum_one", 914045648, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalProductMass_pos_of_joint", 1323836802, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation_eq_relativeEntropy", 2492482027, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation_nonnegative", 313145132, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalPinsker", 1799589220, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalEntropy_relabel", 4287684210, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation_symm", 72156521, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation_relabel_right", 4040468335, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation_pair_chain", 600665668, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation_pair_budget", 4012513285, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.finiteConditionalInformation_zero_of_productLaw", 979496713, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerWeight", 1115136145, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerWeight_nonneg", 2602469480, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerWeight_period", 1938791485, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerWeight_mul", 1908327878, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerWeight_sum_period", 3377185464, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerWeight_prefix_error", 572468251, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerWeight_interval_error", 1602370743, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerWeight_reciprocal_log_error", 4114292896, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.rough_change_variable", 3298753953, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.rough_endpoint_log_mass", 2908605017, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.rough_endpoint_log_le", 2810795379, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.roughExpectation", 1409139233, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.roughIndicator", 1115136145, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.roughDivisorFrequency", 1232289617, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.roughIndicator_self", 1735199534, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.roughIndicator_pair", 1660761844, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.rough_mean_expansion", 854969484, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.rough_second_moment_expansion", 4165148774, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.rough_mean_error", 2880005211, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.rough_variance_le", 135521243, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.windowDecayExponent", 3468892319, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.windowDecayExponent_pos", 1627551322, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.windowDecayExponent_absorbs", 1342339899, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cutH₁", 3468892319, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cutH₂", 3468892319, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cutH₃", 3468892319, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cutH₄", 3468892319, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.scale_endpoint_order", 1499703776, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.endpoint_loglog_first_mass", 878036615, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.endpoint_loglog_second_mass", 2854948138, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.endpoint_log_ratio", 50763610, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.endpoint_stride_budget", 97260413, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.intervalPrimeGowers", 548238231, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.cramerPeriod", 2919446184, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.JEMSPrimeUniformity", 1224325432, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.primePrefix", 801053835, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.ClassicalMertensEstimate", 3944470172, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.ClassicalChebyshevEstimate", 3944470172, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.reciprocal_prime_window_error", 630575938, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.normalizedWindowL1", 130842313, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.quantitative_window_of_estimated_defects", 1000996498, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.ChowlaWeight", 3931117990, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.chowlaValue", 1274347440, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.chowlaValue_abs_le", 941980057, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.chowlaSummand", 1199317239, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.chowlaSummand_abs_le", 156662701, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.chowlaCorrelation", 616002344, false),
  ("FareyGoldbach.QuantitativeOddChowlaScales.full_chowla_iff_one_sided_drift", 830681189, true),
  ("FareyGoldbach.QuantitativeOddChowlaScales.bad_dyadic_scales_count", 2664553701, true)
]

set_option maxHeartbeats 40000000 in
run_cmd do
  let allowed : List Name :=
    ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let mut theoremCount : Nat := 0
  for (raw, expected, isTheorem) in lockedDeclarations do
    let decl := raw.toName
    let some info := (← getEnv).find? decl
      | throwError "Missing locked declaration {decl}"
    unless info.type.hash == expected do
      throwError "Signature changed for {decl}: expected {expected}, found {info.type.hash}"
    let actual := match info with
      | .thmInfo _ => true
      | _ => false
    unless actual == isTheorem do
      throwError "Declaration kind changed for {decl}"
    let dependencies ← Lean.collectAxioms decl
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "Unexpected kernel dependency {dependency} in {decl}"
    let id := mkIdent decl
    elabCommand (← `(command| #check $id:ident))
    if isTheorem then
      elabCommand (← `(command| #print axioms $id:ident))
      theoremCount := theoremCount + 1
  logInfo m!"P27_LOCKED {lockedDeclarations.length} declarations, {theoremCount} theorems"
