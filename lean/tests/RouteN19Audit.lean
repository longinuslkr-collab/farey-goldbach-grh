module

import all FareyGoldbach.N2QCoverageResidual
meta import Lean

/-! # Paper 19 whole-module transitive axiom audit -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := `FareyGoldbach.N2QCoverageResidual
  let some owner := env.getModuleIdx? root
    | throwError "Paper 19 module is missing from the environment."
  let owned := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some owner
  let theoremConstants := owned.filter fun (_, info) => info.isTheorem
  let named := theoremConstants.filter fun (name, _) => !(privateToUserName name).isInternal
  let publicTheorems := named.filter fun (name, _) => !isPrivateName name
  let privateTheorems := named.filter fun (name, _) => isPrivateName name
  let required := [
    ("Detector", "full_parity_orthogonality"),
    ("Detector", "signed_primitive_parity_kernel"),
    ("Detector", "line_product_le"),
    ("Detector", "cutoff_preserves_line"),
    ("Detector", "unnormalized_scalar_eta_independent"),
    ("Detector", "square_principal_tail_ratio"),
    ("Detector", "log_cutoff_tail_support"),
    ("Detector", "log_cutoff_normalized_tail_small"),
    ("Detector", "imbalance_detector_decay"),
    ("Arithmetic", "coprime_mask"),
    ("Arithmetic", "squarefree_gcd_masks"),
    ("Arithmetic", "nonunit_strip_reduction"),
    ("Arithmetic", "small_strip_factorization"),
    ("Arithmetic", "nonunit_character_projector"),
    ("Arithmetic", "exceptional_conductor_gcd"),
    ("Arithmetic", "reflected_slope_param"),
    ("Arithmetic", "fibre_density_coe"),
    ("Arithmetic", "zero_coefficient_convolution"),
    ("Arithmetic", "actual_zero_coefficient_convolution"),
    ("Arithmetic", "eulerCoefficientQ_prime_power"),
    ("Geometry", "frontier_joins"),
    ("Geometry", "directed_swap_iff"),
    ("Geometry", "closure_spectralCovered_eq"),
    ("Geometry", "closed_max_iff"),
    ("Geometry", "compact_strict_parents"),
    ("Geometry", "covered_or_residual"),
    ("Geometry", "balanced_improved_boundary"),
    ("Exponents", "baker_fixed_saving"),
    ("Exponents", "baker_average_rows"),
    ("Exponents", "paper3_balance"),
    ("Exponents", "elementary_rows_real"),
    ("Exponents", "delta_six_parent"),
    ("Exponents", "sharp_budget_positive"),
    ("Exponents", "sharp_upper_smoothing_and_tail"),
    ("Residual", "line_divisor_assembly"),
    ("Residual", "centered_partition"),
    ("Residual", "residual_iff_hardyLittlewood"),
    ("Residual", "residual_implies_distinct_prime_pair_asymptotic")]
  for (sectionName, theoremName) in required do
    let name := Name.str (Name.str root sectionName) theoremName
    unless publicTheorems.any (fun (candidate, _) => candidate == name) do
      throwError m!"Missing public Paper 19 theorem {name}."
  for theoremName in ["zeroDensity_eq_coe_rational", "fullZero_eq_rational_Euler_sum",
      "covered_cell_aggregation", "sum_over_labelled_cells", "centered_fibre_poisson",
      "paper19_residual_iff_hardyLittlewood", "paper19_distinct_prime_asymptotic"] do
    let name := Name.str root theoremName
    unless publicTheorems.any (fun (candidate, _) => candidate == name) do
      throwError m!"Missing public Paper 19 assembly theorem {name}."
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : List Name := []
  for (name, info) in owned do
    if info.isAxiom then
      throwError m!"Paper 19 declares a custom axiom {name}."
    for premise in (← Lean.collectAxioms name) do
      unless allowed.contains premise do
        throwError m!"{name} depends on an unexpected axiom {premise}."
      unless used.contains premise do
        used := premise :: used
  let union := allowed.filter used.contains
  unless union == allowed do
    throwError m!"Paper 19 axiom union {union} does not match {allowed}."
  let generated := theoremConstants.length - named.length
  logInfo m!"Paper 19 axiom audit passed: {owned.length} declarations, \
    {publicTheorems.length} public, {privateTheorems.length} private, \
    {generated} generated theorem constants."
  logInfo m!"Transitive axioms: {union}"
  for sectionName in ["Detector", "Arithmetic", "Geometry", "Exponents", "Residual", "Assembly"] do
    let belongs (name : Name) :=
      if sectionName == "Assembly" then (privateToUserName name).getPrefix == root
      else (Name.str root sectionName).isPrefixOf (privateToUserName name)
    let count (items : List (Name × ConstantInfo)) :=
      (items.filter fun (name, _) => belongs name).length
    logInfo m!"{sectionName}: {count publicTheorems} public, {count privateTheorems} private."
