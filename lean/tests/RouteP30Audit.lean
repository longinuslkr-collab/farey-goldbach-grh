import FareyGoldbach.OddChowlaDynamicalExtremals

/-!
# Route P30 kernel and signature audit

This audit locks the type fingerprint and declaration kind (theorem vs. non-theorem) of
each handwritten public top-level constant in `FareyGoldbach.OddChowlaDynamicalExtremals`.
It verifies module ownership and checks the transitive axiom whitelist (`propext`,
`Classical.choice`, `Quot.sound`) for every owned constant, including private proof
helpers and generated constants.
-/

open Lean Elab Command

private def lockedDeclarations : List (String × UInt64 × Bool) := [
  ("FareyGoldbach.OddChowlaDynamicalExtremals.X_pow_add_one_dvd_mul", 3470813345, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.alpha3_three_telescoping_bound", 72786186, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.alpha5_five_eight_tiles_exact", 4059084004, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.alpha5_five_recurrence_bound", 2060031497, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.colMinParam", 9906956, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.colWeight", 9906956, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.count711", 2546708756, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.delete32", 3386116385, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.deleteOK", 722437228, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight", 3299353064, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_nonneg", 3736876072, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_one", 3842136738, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_rec", 3560847022, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_seven_three_ge", 2667611647, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_zero", 17014672, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dvd_X_pow_add_one_gcd", 1609823497, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dvd_oddSumPoly_comp_pow_iff", 2296420853, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dvd_oddSumPoly_comp_pow_of_coprime", 1837799119, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dyadicMinCost", 188053330, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dyadicMinCost_succ_le", 1590320784, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_cost_rate_tendsto", 3900376998, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_diag_exact", 3576746959, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_global_min_exact", 1693621405, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_global_min_recurrence", 484855361, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_three_layer_sharp", 201539124, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_w21_slack_dvd_seven", 1587660980, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.exists_dyadicMinCost_succ_eq", 3613293647, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.five_point_seven_eleven_coupling", 4207588498, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.hi7", 3918299765, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.invMod", 9906956, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.isPrimeBool", 722437228, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.isPrimeBool_eq_true_iff", 1276304001, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.ledgerDen", 421340980, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.ledgerUpp", 2546708756, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.ledger_four_tier_exact", 703268733, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.lo7", 3918299765, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.maxColCount", 9906956, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.no_scalar_sign_flip_two_three", 1889570813, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.not_dvd_oddSumPoly_comp_pow_of_not_coprime", 2198527401, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly", 4255032402, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_comp_pow_mul", 2266138301, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_eval_one_of_odd", 3245710788, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_mul_X_add_one", 2225556181, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.phi7", 3918299765, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.refined_bounds_and_intervals_exact", 580792916, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.simTile5", 3684163932, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.single_prime_amplitude_le", 1395397691, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.sporadicPrimesFor", 765652932, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_classification_m3_to_m11", 1391388853, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_odd_prime_bound", 1023222765, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_short_brick_deficit", 1971381365, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.supportQ11", 403126073, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.three_point_four_tier_real_bounds", 1233903971, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.tsum_dualWeight", 1142019095, true),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.u21", 3918299765, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.u7", 3918299765, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.v43", 901656037, false),
  ("FareyGoldbach.OddChowlaDynamicalExtremals.weighted_cover_partial_sum", 3319583777, true)
]

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := "FareyGoldbach.OddChowlaDynamicalExtremals".toName
  let some owner := env.getModuleIdx? target
    | throwError "Missing Paper 30 certificate module"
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
  logInfo m!"P30_LOCKED {actual.length} declarations, {theoremCount} theorems, {owned.length} owned constants"

#check FareyGoldbach.OddChowlaDynamicalExtremals.X_pow_add_one_dvd_mul
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.X_pow_add_one_dvd_mul

#check FareyGoldbach.OddChowlaDynamicalExtremals.alpha3_three_telescoping_bound
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.alpha3_three_telescoping_bound

#check FareyGoldbach.OddChowlaDynamicalExtremals.alpha5_five_eight_tiles_exact
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.alpha5_five_eight_tiles_exact

#check FareyGoldbach.OddChowlaDynamicalExtremals.alpha5_five_recurrence_bound
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.alpha5_five_recurrence_bound

#check FareyGoldbach.OddChowlaDynamicalExtremals.colMinParam
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.colMinParam

#check FareyGoldbach.OddChowlaDynamicalExtremals.colWeight
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.colWeight

#check FareyGoldbach.OddChowlaDynamicalExtremals.count711
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.count711

#check FareyGoldbach.OddChowlaDynamicalExtremals.delete32
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.delete32

#check FareyGoldbach.OddChowlaDynamicalExtremals.deleteOK
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.deleteOK

#check FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight

#check FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_nonneg
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_nonneg

#check FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_one
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_one

#check FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_rec
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_rec

#check FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_seven_three_ge
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_seven_three_ge

#check FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_zero
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dualWeight_zero

#check FareyGoldbach.OddChowlaDynamicalExtremals.dvd_X_pow_add_one_gcd
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dvd_X_pow_add_one_gcd

#check FareyGoldbach.OddChowlaDynamicalExtremals.dvd_oddSumPoly_comp_pow_iff
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dvd_oddSumPoly_comp_pow_iff

#check FareyGoldbach.OddChowlaDynamicalExtremals.dvd_oddSumPoly_comp_pow_of_coprime
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dvd_oddSumPoly_comp_pow_of_coprime

#check FareyGoldbach.OddChowlaDynamicalExtremals.dyadicMinCost
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dyadicMinCost

#check FareyGoldbach.OddChowlaDynamicalExtremals.dyadicMinCost_succ_le
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dyadicMinCost_succ_le

#check FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_cost_rate_tendsto
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_cost_rate_tendsto

#check FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_diag_exact
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_diag_exact

#check FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_global_min_exact
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_global_min_exact

#check FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_global_min_recurrence
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_global_min_recurrence

#check FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_three_layer_sharp
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_three_layer_sharp

#check FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_w21_slack_dvd_seven
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.dyadic_w21_slack_dvd_seven

#check FareyGoldbach.OddChowlaDynamicalExtremals.exists_dyadicMinCost_succ_eq
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.exists_dyadicMinCost_succ_eq

#check FareyGoldbach.OddChowlaDynamicalExtremals.five_point_seven_eleven_coupling
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.five_point_seven_eleven_coupling

#check FareyGoldbach.OddChowlaDynamicalExtremals.hi7
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.hi7

#check FareyGoldbach.OddChowlaDynamicalExtremals.invMod
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.invMod

#check FareyGoldbach.OddChowlaDynamicalExtremals.isPrimeBool
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.isPrimeBool

#check FareyGoldbach.OddChowlaDynamicalExtremals.isPrimeBool_eq_true_iff
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.isPrimeBool_eq_true_iff

#check FareyGoldbach.OddChowlaDynamicalExtremals.ledgerDen
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.ledgerDen

#check FareyGoldbach.OddChowlaDynamicalExtremals.ledgerUpp
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.ledgerUpp

#check FareyGoldbach.OddChowlaDynamicalExtremals.ledger_four_tier_exact
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.ledger_four_tier_exact

#check FareyGoldbach.OddChowlaDynamicalExtremals.lo7
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.lo7

#check FareyGoldbach.OddChowlaDynamicalExtremals.maxColCount
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.maxColCount

#check FareyGoldbach.OddChowlaDynamicalExtremals.no_scalar_sign_flip_two_three
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.no_scalar_sign_flip_two_three

#check FareyGoldbach.OddChowlaDynamicalExtremals.not_dvd_oddSumPoly_comp_pow_of_not_coprime
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.not_dvd_oddSumPoly_comp_pow_of_not_coprime

#check FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly

#check FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_comp_pow_mul
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_comp_pow_mul

#check FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_eval_one_of_odd
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_eval_one_of_odd

#check FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_mul_X_add_one
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.oddSumPoly_mul_X_add_one

#check FareyGoldbach.OddChowlaDynamicalExtremals.phi7
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.phi7

#check FareyGoldbach.OddChowlaDynamicalExtremals.refined_bounds_and_intervals_exact
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.refined_bounds_and_intervals_exact

#check FareyGoldbach.OddChowlaDynamicalExtremals.simTile5
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.simTile5

#check FareyGoldbach.OddChowlaDynamicalExtremals.single_prime_amplitude_le
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.single_prime_amplitude_le

#check FareyGoldbach.OddChowlaDynamicalExtremals.sporadicPrimesFor
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.sporadicPrimesFor

#check FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_classification_m3_to_m11
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_classification_m3_to_m11

#check FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_odd_prime_bound
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_odd_prime_bound

#check FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_short_brick_deficit
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.sporadic_short_brick_deficit

#check FareyGoldbach.OddChowlaDynamicalExtremals.supportQ11
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.supportQ11

#check FareyGoldbach.OddChowlaDynamicalExtremals.three_point_four_tier_real_bounds
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.three_point_four_tier_real_bounds

#check FareyGoldbach.OddChowlaDynamicalExtremals.tsum_dualWeight
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.tsum_dualWeight

#check FareyGoldbach.OddChowlaDynamicalExtremals.u21
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.u21

#check FareyGoldbach.OddChowlaDynamicalExtremals.u7
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.u7

#check FareyGoldbach.OddChowlaDynamicalExtremals.v43
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.v43

#check FareyGoldbach.OddChowlaDynamicalExtremals.weighted_cover_partial_sum
#print axioms FareyGoldbach.OddChowlaDynamicalExtremals.weighted_cover_partial_sum
