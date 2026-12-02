module

import all FareyGoldbach.HorocycleSemiprimeSpectrum
meta import Lean

/-! # Paper 22 declaration, proof dependency, and transitive axiom audit -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let auditPath := System.FilePath.mk (← getFileName)
  let leanDir := (auditPath.parent.bind System.FilePath.parent).getD (System.FilePath.mk ".")
  let source ← liftIO <| IO.FS.readFile (leanDir / "FareyGoldbach" / "HorocycleSemiprimeSpectrum.lean")
  let smooth := (source.splitOn ("ContDiff ℝ " ++ "∞")).length - 1
  let analytic := (source.splitOn ("ContDiff ℝ " ++ "⊤")).length - 1
  unless smooth == 4 && analytic == 0 do
    throwError m!"Unexpected smoothness notation counts: infinity={smooth}, top={analytic}."
  unless (source.splitOn "open scoped BigOperators ContDiff Topology").length == 2 do
    throwError "The Paper 22 ContDiff scope declaration changed."

  let env := (← getEnv).setExporting false
  let root := `FareyGoldbach.HorocycleSemiprimeSpectrum
  let finite := Name.str root "Finite"
  let exponents := Name.str root "Exponents"
  let analysis := Name.str root "Analysis"
  let some owner := env.getModuleIdx? root
    | throwError "Paper 22 module is absent."
  let owned := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some owner
  let generated (name : Name) := (privateToUserName name).isInternal
  let publicDecl (name : Name) := !isPrivateName name && !generated name
  let visibility (items : List (Name × ConstantInfo)) :=
    (items.countP fun (n, _) => publicDecl n,
     items.countP fun (n, _) => !generated n && isPrivateName n,
     items.countP fun (n, _) => generated n)
  let theorems := owned.filter fun (_, info) => info.isTheorem
  let (pubDecl, privDecl, genDecl) := visibility owned
  let (pubThm, privThm, genThm) := visibility theorems

  let finiteCore := ["conjugacy_entries", "cover_dilation", "primitive_ray_index",
    "selberg_density", "gcd_completion", "ramanujan_divisibility", "allocated_divisor",
    "centered_residue_fibres", "four_cover_traces", "alias_divisibility_count",
    "prime_pair_variance", "rough_sector_factorization", "allocated_divisor_original_sum",
    "centered_residue_fibres_signed", "rough_sector_sum_reindex",
    "prime_pair_variance_full_budget", "prime_pair_variance_normalize"]
  let exponentCore := ["critical_chain", "sarnak_ubis_exponent", "sieve_cutoff_exponents",
    "continuous_bilinear_exponent", "completed_zero_exponent", "kim_sarnak_threshold",
    "joint_loss_exponent", "continuous_alias_exponent", "old_cusp_exponents",
    "variance_log_budget", "principal_cover_models", "rough_sieve_error_budget",
    "rough_sieve_tail_budget", "rough_sieve_tail_scaled", "rough_sector_tail_from_dyadic"]
  let assemblyCore := ["oddPrimeFilter_neBot", "finiteSpec_holds", "theorem1_assembly",
    "theorem2_assembly", "theorem3_assembly", "theorem4_assembly", "enhancedTypeII_assembly",
    "beyondOneSixth_assembly", "fullMoebius_assembly", "routeO22_assembly", "analytic_bridge",
    "projNorm_rules_out_alpha_one", "projNorm_pos_all_orders", "typeI_saving_above_half",
    "unconditional_outputs_nonzero"]
  let analysisCore := ["whittaker_small_arg_gt_one", "conductor_box_bound", "variance_rows_bound",
    "band_limit_from_parts", "family_lower_from_cusp_bump", "fourth_mass_from_trace",
    "dyadic_tail_to_signed_sectors", "short_arc_aggregate_finite",
    "pair_test_nonempty", "constructed_pair_profile_nonempty",
    "continuous_projection_coordinate_norm", "projection_coordinates_nonzero",
    "bilinear_sumII_sq_le", "poisson_inclusion_exclusion", "poisson_retained_eventually",
    "poisson_square_pos_of_nonzero_row", "band_stripping_at_fixed_cutoff",
    "logarithmic_stripping_range", "eisenstein_sample_at_log_cutoff",
    "primitive_form_basis_nonempty", "short_arc_support_complete",
    "constructed_pair_profile_zero_outside_support", "continuous_projection_not_signed_diagonal",
    "major_arc_cutoff_range", "kernel_sub_jd_eq_kmaj", "major_arc_fourier_identity",
    "stripped_fourier_on_range", "poisson_line_coefficient_zero", "poisson_pair_v_pos",
    "poisson_nonzero_line_summable", "poisson_retained_indexes_nonzero",
    "poisson_square_from_expansion", "poisson_sumII_sq_le",
    "poisson_signed_cutoff_reflect", "poisson_signed_cutoff_frequency_ne_zero",
    "poisson_truncated_eq_signed_sum", "poisson_retained_both_signs",
    "kuznetsov_outside_bound", "kuznetsov_outside_not_superlinear"]
  let required := finiteCore.map (Name.str finite) ++ exponentCore.map (Name.str exponents) ++
    analysisCore.map (Name.str analysis) ++ assemblyCore.map (Name.str root)
  for name in required do
    unless theorems.any (fun (n, _) => n == name && publicDecl n) do
      throwError m!"Missing core public Paper 22 theorem {name}."

  let requiredData := ["oddPrimeFilter", "KernelData", "scaleSemiprime", "scaleRoughBand"]
  let dataFields := (["bandStripCutoff", "stripCutoff", "stripTheta", "stripLogPower",
      "projNorm_nonneg", "projNorm_mono_order"].map (Name.str (Name.str root "KernelData"))) ++
    (["projNorm_nonneg", "projNorm_mono_order"].map
      (Name.str (Name.str root "UnconditionalAnalyticSpec"))) ++
    [Name.str (Name.str analysis "SamplingData") "pairTestOf"] ++
    (["Form", "formFintype", "formNonempty", "projectionCoordinateNorm", "weylCount"].map
      (Name.str (Name.str analysis "EisensteinData"))) ++
    (["typeIIRow", "sumII", "square", "nonzeroTerm", "truncated", "retained"].map
      (Name.str (Name.str analysis "PoissonData")))
  for name in requiredData.map (Name.str root) ++ dataFields do
    unless owned.any (fun (n, _) => n == name && publicDecl n) do
      throwError m!"Missing core public Paper 22 declaration {name}."

  let computed := ["sumII", "rowSquare", "square", "pairIndex", "equalityTerm", "zeroTerm",
      "intersectTerm", "nonzeroTerm", "truncated", "zeroInner", "zeroEnvelope", "shiftJ",
      "signedCutoff", "signedWeight", "completedAt"].map
      (Name.str (Name.str analysis "PoissonData")) ++
    ["bandStripCutoff", "stripCutoff"].map (Name.str (Name.str root "KernelData")) ++
    [Name.str (Name.str analysis "EisensteinData") "weylCount"] ++
    ["pairedValue", "shortArcSupport", "shortPair", "JD", "Kmaj", "fMaj", "fJD"].map
      (Name.str (Name.str analysis "SamplingData")) ++
    ["s", "g", "signedIndex"].map (Name.str (Name.str analysis "PoissonFrequency"))
  for name in computed do
    let some (.defnInfo _) := env.find? name
      | throwError m!"Missing computed Paper 22 definition {name}."
    if (env.getProjectionFnInfo? name).isSome then
      throwError m!"Expected a computed quantity, found a record projection {name}."

  let contracts := ["siegel_sampling", "sharp_progression", "cusp_envelope",
    "major_arc_transfer", "paired_progression", "su_smooth_pairing",
    "prime_counts_and_boundaries", "bilinear_poisson_and_truncation",
    "kuznetsov_separated", "young_continuous_harmonic", "joint_cusp_budget",
    "eisenstein_ray_and_trace", "continuous_projection_and_fourier", "cusp_test_lower_bound",
    "hecke_fourth_mass", "old_and_sparse_whittaker", "sparse_new_eighth_moment",
    "prime_short_arc_variance", "twisted_rough_cancellation", "analyticInputs",
    "variance_rows", "ContinuousBoxBound", "pair_test_profile", "su_smooth_pairing_at",
    "LogCutoffSample", "bilinear_coefficient_input", "poisson_retained_blocks", "poisson_square_expansion",
    "poisson_signed_completion"]
  let assemblyPredicates := ["uniformPowerBound", "littleOOnOddPrimes", "bigOOnOddPrimes",
    "uniformDyadLittleO", "FiniteSpec", "Theorem1", "Theorem2", "Theorem3", "Theorem4",
    "JointCuspBudgetSpec", "EnhancedTypeII", "SparseNewEighthSpec", "PrimeShortArcVarianceSpec",
    "BeyondOneSixth", "TwistedRoughCancellationSpec", "FullMoebius", "UnconditionalAnalyticSpec",
    "RouteO22Assembly", "IndexCoverage", "SemiprimeCount", "RoughSieveEstimate",
    "RoughUnionBound", "PowerSavingTypeI", "SquareRootBudget", "ProjectionUpper",
    "FamilyProjectionLower", "FamilyProjectionAllOrders", "EisensteinNonzero"]
  let rec returnsProp : Expr → Bool
    | .forallE _ _ body _ => returnsProp body
    | .sort .zero => true
    | _ => false
  for name in contracts.map (Name.str analysis) ++ assemblyPredicates.map (Name.str root) do
    let some (_, info) := owned.find? (fun (n, _) => n == name && publicDecl n)
      | throwError m!"Missing public Paper 22 predicate {name}."
    unless returnsProp info.type do
      throwError m!"{name} does not return Prop."

  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : List Name := []
  for (name, info) in owned do
    if info.isAxiom then
      throwError m!"Custom axiom owned by Paper 22: {name}."
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError m!"Unexpected transitive axiom {ax} in {name}."
      unless used.contains ax do
        used := ax :: used
  let union := allowed.filter used.contains
  unless union == allowed do
    throwError m!"Transitive axiom union {union} differs from {allowed}."

  -- Follow proof/value expressions, never the statement field of a declaration.
  -- Counting theorem declarations also prevents a namespace from passing merely
  -- because it supplies a definition occurring in a local type annotation.
  let proofClosure (entry : Name) : CommandElabM NameHashSet := do
    let mut visited : NameHashSet := ({} : NameHashSet).insert entry
    let mut pending := [entry]
    while let name :: rest := pending do
      pending := rest
      let some info := env.find? name
        | throwError m!"Declaration absent while traversing {entry}: {name}."
      if let some value := info.value? (allowOpaque := true) then
        for dep in value.getUsedConstants do
          if env.getModuleIdxFor? dep == some owner && !visited.contains dep then
            visited := visited.insert dep
            pending := dep :: pending
    return visited
  let route := Name.str root "routeO22_assembly"
  let bridge := Name.str root "analytic_bridge"
  let finiteBridge := Name.str root "finiteSpec_holds"
  for entry in [route, bridge] do
    let reachable := ← proofClosure entry
    let theoremDeps := theorems.filter fun (name, _) => name != entry && reachable.contains name
    let count (group : Name) :=
      theoremDeps.countP fun (name, _) => group.isPrefixOf (privateToUserName name)
    let f := count finite
    let x := count exponents
    let a := count analysis
    unless f > 0 && x > 0 && a > 0 do
      throwError m!"Incomplete proof dependency graph for {entry}: \
        Finite={f}, Exponents={x}, Analysis={a}."
    if entry == route then
      unless reachable.contains bridge do
        throwError m!"{entry} does not use the root analytic bridge {bridge}."
      unless reachable.contains finiteBridge do
        throwError m!"{entry} does not use the root finite bridge {finiteBridge}."
    let bridgeLinks := ["allocated_divisor_original_sum", "ramanujan_divisibility",
        "ramanujan_harmonic", "centered_residue_fibres_signed", "prime_pair_variance_full_budget", "rough_sector_factorization"].map
        (Name.str finite) ++
      ["rough_sector_tail_from_dyadic", "rough_sieve_tail_scaled"].map (Name.str exponents) ++
      ["conductor_box_bound", "variance_rows_bound", "dyadic_tail_to_signed_sectors",
        "short_arc_aggregate_finite", "band_limit_from_parts", "bilinear_sumII_sq_le",
        "poisson_inclusion_exclusion", "poisson_square_from_expansion", "poisson_sumII_sq_le",
        "poisson_truncated_eq_signed_sum",
        "band_stripping_at_fixed_cutoff", "eisenstein_sample_at_log_cutoff",
        "stripped_fourier_on_range", "major_arc_fourier_identity"].map (Name.str analysis)
    let routeLinks := [Name.str exponents "sieve_cutoff_exponents",
      Name.str exponents "continuous_bilinear_exponent",
      Name.str exponents "completed_zero_exponent", Name.str exponents "continuous_alias_exponent",
      Name.str root "projNorm_rules_out_alpha_one", Name.str root "typeI_saving_above_half",
      Name.str root "projNorm_pos_all_orders", Name.str analysis "projection_coordinates_nonzero"]
    for link in bridgeLinks ++ (if entry == route then routeLinks else []) do
      unless reachable.contains link do
        throwError m!"Missing proof dependency from {entry} to {link}."
    liftIO <| IO.println s!"{entry}: transitive same-module theorem dependencies \
      {theoremDeps.length} total (Finite {f}, Exponents {x}, Analysis {a})."

  let frozenCounts : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
    (889, 695, 20, 174, 441, 281, 18, 142)
  let actualCounts := (owned.length, pubDecl, privDecl, genDecl,
    theorems.length, pubThm, privThm, genThm)
  unless actualCounts == frozenCounts do
    throwError m!"Paper 22 declaration/theorem counts changed: {actualCounts}, expected {frozenCounts}."

  liftIO <| IO.println s!"Smoothness notation: infinity {smooth}, top {analytic}."
  liftIO <| IO.println s!"Paper 22 axiom audit passed."
  liftIO <| IO.println s!"Owned declarations: {owned.length} total, {pubDecl} public, \
    {privDecl} private, {genDecl} generated."
  liftIO <| IO.println s!"Owned theorems: {theorems.length} total, {pubThm} public, \
    {privThm} private, {genThm} generated."
  liftIO <| IO.println s!"Transitive axioms: {union}"
  liftIO <| IO.println s!"Verified {required.length} core theorems, \
    {contracts.length} analytic contracts, and {assemblyPredicates.length} assembly predicates."

  let groups := [("Finite identities", some finite), ("Exponent ledger", some exponents),
    ("Analytic contracts", some analysis), ("Shared data and assembly", none)]
  let inGroup (groupPrefix : Option Name) (name : Name) :=
    let n := privateToUserName name
    match groupPrefix with
    | some p => p.isPrefixOf n
    | none => !finite.isPrefixOf n && !exponents.isPrefixOf n && !analysis.isPrefixOf n
  for (label, groupPrefix) in groups do
    let ds := owned.filter fun (n, _) => inGroup groupPrefix n
    let ts := theorems.filter fun (n, _) => inGroup groupPrefix n
    let (dp, dv, dg) := visibility ds
    let (tp, tv, tg) := visibility ts
    liftIO <| IO.println s!"{label}: declarations {ds.length} ({dp} public, {dv} private, {dg} generated), \
      theorems {ts.length} ({tp} public, {tv} private, {tg} generated)."

open FareyGoldbach.HorocycleSemiprimeSpectrum
open Filter

-- Replay the reviewer's record update against the full analytic input.
example (D : KernelData) (X : Analysis.AnalyticData D) :
    ¬ Analysis.analyticInputs D
      { X with P := { X.P with frequency := fun q b => { X.P.frequency q b with ν := 1 } } } := by
  intro h
  let _ : NeBot oddPrimeFilter := oddPrimeFilter_neBot
  have hs := Analysis.poisson_retained_both_signs D _ h.poisson.2.1 1 zero_lt_one
  obtain ⟨_, hneg, _⟩ := hs.exists
  obtain ⟨_, _, hfalse⟩ := hneg
  change (1 : ℤ) < 0 at hfalse
  omega

run_cmd liftIO <| IO.println "Poisson regression: forcing every retained nu to 1 is rejected."

-- Replay the outside-weight replacement while preserving the retained blocks.
example (D : KernelData) (X : Analysis.AnalyticData D) :
    ¬ Analysis.analyticInputs D
      { X with P := { X.P with outside := fun q b => ((q : ℝ) + 1) *
          (1 + |X.P.aScale q * Real.sqrt (q : ℝ) / Real.sqrt (X.P.levelR q b)|) } } := by
  intro h
  let _ : NeBot oddPrimeFilter := oddPrimeFilter_neBot
  have hneq := Analysis.kuznetsov_outside_not_superlinear D _ h.separation 1 zero_lt_one
  have hret := Analysis.poisson_retained_eventually D _ _ h.poisson 1 zero_lt_one
  have hfalse : ∀ᶠ q : ℕ in oddPrimeFilter, False := by
    filter_upwards [hneq, hret] with q hn hr
    obtain ⟨b, hb⟩ := hr.1
    exact hn b hb rfl
  exact hfalse.exists.choose_spec

run_cmd liftIO <| IO.println "Kuznetsov regression: superlinear outside rescaling is rejected."
