module

import all FareyGoldbach.HorocycleMoebiusBalanced
meta import Lean

/-! # Paper 17 whole-module certificate audit -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := `FareyGoldbach.HorocycleMoebiusBalanced
  let some index := env.getModuleIdx? root
    | throwError "Paper 17 certificate module is missing."
  let owned := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some index
  let theoremConstants := owned.filter fun (_, info) => info.isTheorem
  let visible := theoremConstants.filter fun (name, _) => !(privateToUserName name).isInternal
  let publicNames := visible.filter fun (name, _) => !isPrivateName name
  let privateNames := visible.filter fun (name, _) => isPrivateName name
  let groups := [
    ("Matrices", ["conj_g", "conj_real", "lower_unipotent_mem_GammaUpper", "hecke_cover",
      "hecke_intersection", "cover_degree", "progression_rebase", "progression_rebase_stride",
      "progression_empty", "reflect_kernel"]),
    ("Sieve", ["ramare_coeff", "occupied_prime_block", "upper_block_modulus", "crt_forbidden_classes", "selberg_square_and_form",
      "abs_selbergCoeff_le_one", "selberg_density_exact", "selberg_square_majorizes",
      "square_factor_sieve_error", "ramare_square_factor_error", "two_forbidden_residues"]),
    ("Arithmetic", ["bilinear_fiber", "gcd_reduce", "kloosterman_inverse_reindex",
      "kloosterman_mod_one", "kloosterman_neg_neg", "atkin_moduli_phase", "atkin_phase_sum",
      "atkin_integral_matrix", "hecke_divisor_inversion", "oldform_density_exact", "oldform_density_le"]),
    ("HeathBrown", ["heathBrownThree"]),
    ("Characters", ["paritySpec", "gaussParitySpec", "periodization_apply", "local_periodization"]),
    ("Exponents", ["thetaThresholds", "shortSaving_pos", "shortSaving_peak",
      "shortSaving_peak_iff", "shortSaving_one_eighth", "longSmoothSaving", "stripSaving",
      "smoothPartSaving", "stratified_error_exponent", "two_residue_error_exponent",
      "mellin_scale", "local_tile_scale", "continuous_moment_scale", "ramanujan_moment_scale"]),
    ("Dyadic", ["stratified_density_pow", "selberg_support_absorption", "selberg_bilateral"]),
    ("Interfaces", ["progression_empty"]),
    ("Moving", ["theorem1", "theorem1_from_strata", "theorem3a", "stratified_assembly", "mobius_stripping",
      "liouville_sign_indicator", "sign_class_assembly"]),
    ("Bounds", ["theorem2", "theorem3b"])]
  for (group, names) in groups do
    for shortName in names do
      let name := Name.str (Name.str root group) shortName
      unless publicNames.any (fun (candidate, _) => candidate == name) do
        throwError m!"Missing Paper 17 public theorem {name}."
  let specs := [
    ("Matrices", "ConjGSpec", "conj_g"),
    ("Matrices", "ConjRealSpec", "conj_real"),
    ("Matrices", "LowerSpec", "lower_period"),
    ("Matrices", "HeckeCoverSpec", "hecke_cover"),
    ("Matrices", "HeckeIntersectionSpec", "hecke_intersection"),
    ("Matrices", "CoverDegreeSpec", "cover_degree"),
    ("Matrices", "ProgressionRebaseSpec", "progression_rebase"),
    ("Matrices", "ReflectionSpec", "reflect_kernel"),
    ("Sieve", "RamareSpec", "ramare_coeff"),
    ("Sieve", "OccupiedSpec", "occupied_prime_block"),
    ("Sieve", "UpperBlockSpec", "upper_block_modulus"),
    ("Sieve", "CRTCountSpec", "crt_forbidden_classes"),
    ("Sieve", "SelbergFormSpec", "selberg_square_and_form"),
    ("Arithmetic", "FiberSpec", "bilinear_fiber"),
    ("Arithmetic", "GcdReduceSpec", "gcd_reduce"),
    ("Arithmetic", "KlScaleSpec", "kloosterman_inverse_reindex"),
    ("Arithmetic", "KlOneSpec", "kloosterman_mod_one"),
    ("Arithmetic", "AtkinPhaseSpec", "atkin_moduli_phase"),
    ("Arithmetic", "AtkinMatrixSpec", "atkin_integral_matrix"),
    ("Arithmetic", "HeckeInversionSpec", "hecke_divisor_inversion"),
    ("HeathBrown", "HB3Spec", "heathBrownThree"),
    ("Characters", "ParitySpec", "paritySpec"),
    ("Characters", "GaussParitySpec", "gaussParitySpec")]
  for (group, spec, proof) in specs do
    let groupName := Name.str root group
    let statement := Name.str groupName spec
    let certificate := Name.str groupName proof
    let some (_, info) := publicNames.find? (fun (name, _) => name == certificate)
      | throwError m!"Missing proof {certificate} for {statement}."
    unless info.type.isConstOf statement do
      throwError m!"The type of {certificate} does not match {statement}."
  let contracts := ["siegel_mean", "cusp_cutoffs", "hecke_pairing", "kl_sharp_progression",
    "mertens_sieve_support", "residue_poisson_and_tails", "signed_inverse_kuznetsov",
    "bessel_transforms", "di_unshifted", "bm_stretch_atkin_lehner", "kim_sarnak_parameters",
    "young_eisenstein", "divisor_ramanujan_weil", "perron_cutoff",
    "conditional_grh_comparison", "paper10_afe", "paper10_scalar_transfer", "kl_basepoint", "sharp_sieve_support",
    "euler_reciprocal", "perron_and_conditional_comparison", "paper10_afe_and_scalar_transfer"]
  for shortName in contracts do
    let name := Name.str (Name.str root "Interfaces") shortName
    unless owned.any (fun (candidate, _) => candidate == name) do
      throwError m!"Missing Paper 17 analytic contract {name}."
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : List Name := []
  for (name, info) in owned do
    if info.isAxiom then
      throwError m!"Paper 17 declares a custom axiom {name}."
    for premise in (← Lean.collectAxioms name) do
      unless allowed.contains premise do
        throwError m!"{name} depends on an unexpected axiom {premise}."
      unless used.contains premise do
        used := premise :: used
  unless allowed.all used.contains do
    throwError m!"Expected the exact standard-axiom set, found {used}."
  logInfo m!"Paper 17 axiom audit passed. {owned.length} module constants,     {publicNames.length} public theorems, {privateNames.length} private theorems,     {theoremConstants.length - visible.length} generated internal theorems."
  logInfo m!"Transitive axioms: {allowed.filter used.contains}"
  for (group, names) in groups do
    let groupName := Name.str root group
    let count (results : List (Name × ConstantInfo)) :=
      (results.filter fun (name, _) => groupName.isPrefixOf (privateToUserName name)).length
    logInfo m!"{group}: {count publicNames} public, {count privateNames} private,       {names.length} required exports verified."
  logInfo m!"Appendix A: {specs.length} typed certificates verified."
  logInfo m!"Analytic contracts: {contracts.length} declarations verified."

