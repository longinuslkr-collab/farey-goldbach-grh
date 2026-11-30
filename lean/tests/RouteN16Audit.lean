module

import all FareyGoldbach.MajorArcSchatten4
meta import Lean

/-! # Paper 16 finite certificate audit -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let target := `FareyGoldbach.MajorArcSchatten4
  let env ← getEnv
  let some moduleIndex := env.getModuleIdx? target
    | throwError m!"The audited module {target} is missing."
  let localConstants := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some moduleIndex
  let allTheorems := localConstants.filter fun (_, info) => info.isTheorem
  let namedTheorems := allTheorems.filter fun (name, _) =>
    !(privateToUserName name).isInternal
  let publicTheorems := namedTheorems.filter fun (name, _) => !isPrivateName name
  let privateTheorems := namedTheorems.filter fun (name, _) => isPrivateName name
  let core := [
    "gram_fourth_eq", "bilinear_fourth_le", "major_minor_bilinear_le",
    "markov_card_le", "trace_rank_floor", "trace_compression_monotone",
    "major_minor_bilinear_window_le", "subwindow_fourth_le", "hard_window_contractions",
    "entrywise_from_residue_budget", "rank_lower_scaled", "raw_zero_mode_spike",
    "reduced_center_unique", "ramanujan_mobius_rearrange", "local_divisor_coeff",
    "additive_parseval", "multiplicative_parseval", "principal_correlation_fourier",
    "principal_correlation_energy", "principal_correlation_uniform",
    "twist_parseval", "twist_moment_bound", "twist_moment_weyl_grh",
    "twist_average_split", "twist_mean_frobenius_eq", "exceptional_twist_bound",
    "good_twist_simultaneous", "shifted_prime_spike_location",
    "quadratic_model_transform", "quadratic_model_incidence", "quadratic_model_fourth_lower",
    "quadratic_model_fourth_lower_scale", "quadratic_model_window_card",
    "quadratic_model_canonical_window_fourth", "ramanujan_divisor_expansion",
    "fiber_poisson_scale_ratio", "fixed_criterion_reduction", "fixed_criterion_bilinear",
    "shifted_sector_target", "shifted_divisor_target_parameters",
    "d3_lattice_coordinates", "d3_cover_conjugacy", "d3_cyclic_count", "d3_gcd_budget",
    "d3_gcd_center", "d3_cover_divisibility", "d3_cover_period", "d3_hnf_fiber_count",
    "d3_hecke_degree_hnf", "d3_cyclic_degree_square_divisors", "d3_weighted_moment",
    "d3_gcd_fiber_card", "d3_column_gcd_reindex",
    "d3_sample_gram", "d3_zero_frequency", "d3_principal_zero_budget",
    "d3_nonzero_frequency_equiv", "d3_discrepancy_to_trace", "d3_discrepancy_trace_budget_iff",
    "d3_fixed_bilinear",
    "principal_balance", "nonprincipal_exponent", "fiber_ratio_exponent",
    "fiber_ratio_identity", "high_sector_exponent", "low_sector_gap", "schatten_cut_exponent",
    "weyl_trace_exponent", "coefficient_threshold", "exception_exponent",
    "exception_sublinear", "grh_trace_exponent", "rank_lower_exponent",
    "exception_with_epsilon_sublinear", "zero_mode_exponent",
    "d3_lattice_second_coordinate", "d3_hecke_lower_left", "d3_gcd_count_cancellation",
    "d3_gcd_sum", "d3_gram_square", "d3_discrepancy_exponent", "d3_haar_trace_exponent",
    "d3_fixed_cut_exponent", "d3_major_handoff", "d3_raw_exponent"]
  for leaf in core do
    let name := Name.str target leaf
    unless publicTheorems.any (fun (candidate, _) => candidate == name) do
      throwError m!"Missing public core theorem {name}."
  for leaf in ["fourthMoment", "bilinearValue", "ShiftedPrimeSupply",
      "quadratic_ratio_equiv", "d3_oriented_primitive_equiv", "d3CyclicDegree"] do
    let name := Name.str target leaf
    unless localConstants.any (fun (candidate, _) => candidate == name) do
      throwError m!"Missing public certificate definition {name}."

  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : List Name := []
  for (name, info) in localConstants do
    if info.isAxiom then
      throwError m!"The module declares an axiom {name}."
    if info.isTheorem then
      for premise in (← Lean.collectAxioms name) do
        unless allowed.contains premise do
          throwError m!"{name} depends on an unexpected axiom {premise}."
        unless used.contains premise do
          used := premise :: used
  let actual := allowed.filter used.contains
  unless actual == allowed do
    throwError m!"The module's transitive axiom set differs from the expected set: {actual}."

  let group (name : Name) : String := Id.run do
    let leaf := (privateToUserName name).getString!
    if leaf.endsWith "_exponent" || leaf.endsWith "_sublinear" ||
        leaf == "coefficient_threshold" || leaf == "principal_balance" ||
        leaf == "low_sector_gap" || leaf == "d3_major_handoff" then return "Exponent ledger"
    if leaf.startsWith "d3_" then return "D3"
    if leaf.startsWith "quadratic_" || leaf.startsWith "additive_" ||
        leaf.startsWith "multiplicative_" || leaf.startsWith "ramanujan_" ||
        leaf == "local_divisor_coeff" || leaf.startsWith "gauss_" then return "Fourier"
    if leaf.startsWith "twist_" || leaf.startsWith "principal_correlation_" ||
        leaf.startsWith "ratio" || leaf.startsWith "weighted_ratio" ||
        leaf.endsWith "_twist_bound" || leaf.startsWith "good_twist_" ||
        leaf == "coefficient_fourth_bound" then return "Twist average"
    if leaf.startsWith "shifted_" || leaf.startsWith "fiber_" ||
        leaf == "reduced_center_unique" || leaf.startsWith "fixed_" then return "Arithmetic and conditional"
    return "Matrix and auxiliary"
  logInfo m!"Paper 16 axiom audit passed: {publicTheorems.length} public, \
    {privateTheorems.length} private theorems, \
    {allTheorems.length - namedTheorems.length} internal theorem declarations."
  logInfo m!"Transitive axioms: {actual}"
  logInfo m!"Checked all {core.length} required public core theorems."
  for sectionName in ["Matrix and auxiliary", "Fourier", "Twist average",
      "Arithmetic and conditional", "D3", "Exponent ledger"] do
    let count (items : List (Name × ConstantInfo)) :=
      (items.filter fun (name, _) => group name == sectionName).length
    logInfo m!"{sectionName}: {count publicTheorems} public, {count privateTheorems} private."
