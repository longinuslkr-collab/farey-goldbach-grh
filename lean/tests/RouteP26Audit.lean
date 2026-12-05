import FareyGoldbach.GoldbachComplementsPD1

/-! Compile-time audit of the Paper 26 conditional certificate. -/

open Lean Elab Command
open FareyGoldbach.GoldbachComplementsPD1
open scoped BigOperators Topology

/-- Head constants, binder names and binder explicitness are part of the lock. -/
private def binderSignature : Expr → UInt64
  | .forallE n a b i | .lam n a b i =>
      mixHash (mixHash (hash n) (hash (reprStr i)))
        (mixHash (binderSignature a) (binderSignature b))
  | .letE n a v b _ =>
      mixHash (hash n) (mixHash (binderSignature a)
        (mixHash (binderSignature v) (binderSignature b)))
  | .app f a => mixHash (binderSignature f) (binderSignature a)
  | .mdata _ e | .proj _ _ e => binderSignature e
  | _ => 0

private def signatureFingerprint (decls : List (Name × ConstantInfo)) : UInt64 :=
  decls.foldl (fun acc (n, info) =>
    mixHash acc (mixHash (hash n) (mixHash (hash info.levelParams)
      (mixHash (hash info.type) (binderSignature info.type))))) 0

private def certificateCatalog (env : Environment) (mod : Name) :
    CommandElabM (List (Name × ConstantInfo) × List (Name × ConstantInfo)) := do
  let some owner := env.getModuleIdx? mod
    | throwError "The certificate module is missing."
  let owned := env.constants.toList.filter fun (n, _) => env.getModuleIdxFor? n == some owner
  let visible := (owned.filter fun (n, _) => !(isPrivateName n || n.isInternal)).mergeSort
    fun a b => a.1.toString ≤ b.1.toString
  pure (owned, visible)

private def authoredTheorems : List Name := [
  ``Bonferroni.elementary_zero,
  ``Bonferroni.truncate_zero,
  ``Bonferroni.elementary_nonneg,
  ``Bonferroni.truncate_eq_sum,
  ``Bonferroni.avoidanceProduct_bounds,
  ``Bonferroni.signedRemainder_bounds,
  ``Bonferroni.odd_truncate_upper,
  ``Bonferroni.even_truncate_lower,
  ``Bonferroni.mergedAvoidance,
  ``Bonferroni.mergedParameter_bounds,
  ``Bonferroni.finset_truncate_bounds,
  ``Bonferroni.factorial_mul_elementary_le,
  ``Bonferroni.elementary_le_power_div_factorial,
  ``Bonferroni.weighted_remainder_bound,
  ``Bonferroni.factorial_lower_exp,
  ``Bonferroni.cutoff_decay,
  ``Bonferroni.ceiling_cutoff_decay,
  ``Bonferroni.compatible_exponents,
  ``Bonferroni.rounding_margin,
  ``Bonferroni.halfPlane_radius,
  ``Bonferroni.elementary_eq_powersetCard,
  ``Bonferroni.marked_sites_bounds,
  ``Bonferroni.successive_truncations_gap,
  ``Bonferroni.weighted_ceiling_cutoff_decay,
  ``BoxCRT.InnerBox.lower_pos,
  ``BoxCRT.InnerBox.upper_lt_one,
  ``BoxCRT.tupleFactor_dvd,
  ``BoxCRT.tupleProduct_pos,
  ``BoxCRT.mem_band,
  ``BoxCRT.mem_rawTuples,
  ``BoxCRT.mem_puncturedTuples,
  ``BoxCRT.rawTuple_prime,
  ``BoxCRT.tupleProduct_coprime_iff,
  ``BoxCRT.tupleProduct_squarefree,
  ``BoxCRT.orderedInjections_exact,
  ``BoxCRT.card_orderedInjections_le,
  ``BoxCRT.card_slotProduct_le,
  ``BoxCRT.card_disjoint_slots,
  ``BoxCRT.primeFactors_tupleProduct,
  ``BoxCRT.card_tupleProduct_fiber_le,
  ``BoxCRT.fStar_le_descFactorial,
  ``BoxCRT.fStar_le_slotProduct,
  ``BoxCRT.fStar_mul_smallPrime,
  ``BoxCRT.clamp_mem_unitInterval,
  ``BoxCRT.boundedGN_mul_smallPrime,
  ``BoxCRT.crt_compatible,
  ``BoxCRT.crt_uniqueClass,
  ``BoxCRT.crt_adjoin_coprime,
  ``BoxCRT.crt_density_coprime,
  ``BoxCRT.principal_pair_cancellation,
  ``BoxCRT.card_primeSet_le_floor_logBudget,
  ``BoxCRT.card_removedBand_le_floor,
  ``BoxCRT.removedBand_mass_le,
  ``BoxCRT.eligibleFactors_card_le_floor,
  ``BoxCRT.CN_le_Cx,
  ``BoxCRT.deletion_error,
  ``BoxCRT.marked_prime_reciprocal_loss,
  ``BoxCRT.twoSlotInjection_regression,
  ``BoxCRT.tupleProduct_dvd_iff,
  ``BoxCRT.fStar_eq_slotProduct_of_disjoint,
  ``BoxCRT.boundedGN_eq_of_abs_le,
  ``BoxCRT.markedPrimeLoss,
  ``StickDensity.prefixMass_zero,
  ``StickDensity.prefixMass_full,
  ``StickDensity.prefixMass_cons,
  ``StickDensity.prefixMass_mono,
  ``StickDensity.openSimplex_cons,
  ``StickDensity.prefixMass_lt_of_openSimplex,
  ``StickDensity.weight_mul_factorialDensity,
  ``StickDensity.weight_mul_factorialDensity_unit,
  ``StickDensity.density_zero,
  ``StickDensity.density_cons,
  ``StickDensity.density_pos,
  ``StickDensity.simplexIntegral_succ,
  ``StickDensity.simplexIntegral_const_mul,
  ``StickDensity.conditionalDensity_integral,
  ``StickDensity.simplexIntegral_density,
  ``StickDensity.volume_diagonal,
  ``StickDensity.tailMass_eq,
  ``StickDensity.tailMass_le_of_prefix_close,
  ``StickDensity.simplexIntegral_congr,
  ``StickDensity.simplexIntegral_weightedFactorialDensity,
  ``StickDensity.density_layer_intervalIntegrable,
  ``StickDensity.tailMass_tendsto_zero,
  ``StickDensity.continuous_l1Truncate,
  ``StickDensity.norm_sub_l1Truncate,
  ``StickDensity.norm_sub_l1Truncate_of_mass_one,
  ``StickDensity.continuous_l1Extend,
  ``StickDensity.l1Extend_prefix,
  ``StickDensity.prefixMass_succ,
  ``StickDensity.sizeBiasWeight_cons_zero,
  ``StickDensity.sizeBiasWeight_cons_succ,
  ``StickDensity.sizeBiasWeight_mem_Ioo,
  ``StickDensity.unfoldStick_mem_openSimplex,
  ``StickDensity.sizeBiasWeight_unfoldStick,
  ``StickDensity.unfoldStick_sizeBiasWeight,
  ``InnerBoxes.continuous_prefix,
  ``InnerBoxes.prefix_apply_lt,
  ``InnerBoxes.norm_tail_eq,
  ``InnerBoxes.finite_tail_le,
  ``InnerBoxes.weak_of_finiteDimWeak,
  ``InnerBoxes.eventually_evenCenters,
  ``InnerBoxes.tendsto_evenCenters_iff,
  ``InnerBoxes.tendsto_comp_even,
  ``InnerBoxes.sieveRate_tendsto_zero,
  ``InnerBoxes.markRate_tendsto_zero,
  ``InnerBoxes.fourStage_tendsto,
  ``InnerBoxes.finite_deweight,
  ``InnerBoxes.centered_limit_of_reflection,
  ``InnerBoxes.mem_primeSample,
  ``InnerBoxes.primeSample_nonempty,
  ``InnerBoxes.factorAt_pos,
  ``InnerBoxes.antitone_factorAt,
  ``InnerBoxes.factorLogs_apply,
  ``InnerBoxes.factorLogs_nonneg,
  ``InnerBoxes.antitone_factorLogs,
  ``InnerBoxes.factorLogs_norm,
  ``InnerBoxes.fullFactorVector_fullMass,
  ``InnerBoxes.fullFactorVector_antitone,
  ``InnerBoxes.goldbachVector_apply,
  ``InnerBoxes.goldbachVector_scale,
  ``InnerBoxes.goldbachVector_dist,
  ``BoxCRT.fStar_le_occurrenceBoxes,
  ``BoxCRT.CN_eq_puncturedBand_prod,
  ``BoxCRT.squareMultipleUnion_mem,
  ``BoxCRT.squareMultipleUnion_card_le,
  ``BoxCRT.countedTuples_eq_unpunctured_of_prime_not_dvd,
  ``BoxCRT.reflectedDeletion_exceptionCount_le,
  ``InnerBoxes.sampleMeasure_probability,
  ``InnerBoxes.integral_sampleMeasure,
  ``InnerBoxes.ae_sampleMeasure,
  ``InnerBoxes.integral_primeLaw,
  ``InnerBoxes.normalizedLaw_support,
  ``InnerBoxes.meanScaleError_nonneg,
  ``InnerBoxes.meanScaleError_le,
  ``InnerBoxes.meanScaleError_tendsto,
  ``InnerBoxes.weak_goldbachLaw_of_normalizedLaw,
  ``InnerBoxes.boxMoment_nonneg,
  ``InnerBoxes.fStar_le_moment_of_scale,
  ``InnerBoxes.CN_tendsto_boxDensity,
  ``InnerBoxes.boxPrimeAverage_eq,
  ``InnerBoxes.boxPrimeAverage_tendsto,
  ``InnerBoxes.boxPrimeAverage_le_normalizedMoment,
  ``InnerBoxes.normalizedLaw_boxLower,
  ``InnerBoxes.goldbach_complements_pd1,
  ``InnerBoxes.goldbach_complements_pd1_along
]

/-- Inspect the imported environment so generated public theorems are audited as well. -/
elab "#p26_lock " moduleId:ident expectedPublic:num expectedTheorems:num expectedHash:num
    : command => do
  let env := (← getEnv).setExporting false
  let (owned, visible) ← certificateCatalog env moduleId.getId
  let thms := visible.filter fun (_, info) => info.isTheorem
  let fingerprint := signatureFingerprint visible
  unless visible.length == expectedPublic.getNat && thms.length == expectedTheorems.getNat &&
      fingerprint == UInt64.ofNat expectedHash.getNat do
    throwErrorAt moduleId "P26 catalog mismatch. Public={visible.length}, theorems={thms.length}, signature={fingerprint}."
  let catalog : List Name := thms.map Prod.fst
  unless authoredTheorems.Nodup do
    throwError "A source theorem occurs twice in the audit manifest."
  for n in authoredTheorems do
    unless catalog.contains n do
      throwError "Missing source theorem {n}."
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : List Name := []
  for (n, info) in owned do
    if info.isAxiom then throwError "Unexpected premise declaration at {n}."
    for dep in ← Lean.collectAxioms n do
      unless allowed.contains dep do
        throwError "Unexpected transitive dependency {dep} at {n}."
      unless used.contains dep do used := dep :: used
  for (n, _) in thms do
    let id := mkIdent n
    elabCommand (← `(command| #check @$id:ident))
    elabCommand (← `(command| #print axioms $id:ident))
  logInfo m!"P26_AUDIT public={visible.length} theorems={thms.length} named={authoredTheorems.length} signature={fingerprint} dependencies={allowed.filter used.contains}"

/- Lock every public declaration type and check the proof dependencies. -/
set_option maxHeartbeats 0 in
#p26_lock FareyGoldbach.GoldbachComplementsPD1 298 202 15160554120726067550

section SignatureRegressions

open Filter MeasureTheory

#check @InnerBoxes.ReflectedGraphInputs
#check @InnerBoxes.ZeroFreeHalfPlaneInput
#check @InnerBoxes.BharadwajRodgersCriterion
#check @InnerBoxes.PrimeNumberTheoremStrip
#check @InnerBoxes.PrimeBandInput

example : (15 / 16 : ℚ) - 1 / 64 = 59 / 64 ∧ (11 / 12 : ℚ) < 59 / 64 ∧
    (15 / 16 : ℚ) - 1 / 32 = 29 / 32 ∧ (29 / 32 : ℚ) < 11 / 12 :=
  Bonferroni.halfPlane_radius

example : ((Finset.univ : Finset (Fin 2 → Fin 3)).filter
    (fun q => q 0 ∈ ({0, 1} : Finset (Fin 3)) ∧
      q 1 ∈ ({1, 2} : Finset (Fin 3)) ∧ q 0 ≠ q 1)).card = 3 :=
  BoxCRT.twoSlotInjection_regression

example (σ : ℝ) (hzero : InnerBoxes.ZeroFreeHalfPlaneInput σ)
    (hGraph : InnerBoxes.ReflectedBoxFamily σ)
    (hPNT : InnerBoxes.PrimeNumberTheoremStrip InnerBoxes.primeStripMass)
    (hBand : InnerBoxes.PrimeBandInput) (μ : ProbabilityMeasure InnerBoxes.L1)
    (hPD : InnerBoxes.PD1Law μ) (hBR : InnerBoxes.BharadwajRodgersCriterion μ) :
    Tendsto InnerBoxes.goldbachLaw InnerBoxes.evenCenters (𝓝 μ) :=
  InnerBoxes.goldbach_complements_pd1 σ hzero hGraph hPNT hBand μ hPD hBR

end SignatureRegressions

