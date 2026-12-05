import FareyGoldbach.PrimePowerWeilCompressions
import Lean

/-! Paper 24 certificate signatures and transitive dependency audit. -/

open Lean Elab Command
open FareyGoldbach.PrimePowerWeilCompressions
open scoped BigOperators Matrix

section Signatures
#check @sameFiber_zero
#check @sameFiber_top
#check @E_hermitian
#check @E_mul
#check @E_idempotent
#check @E_zero_entry
#check @E_top
#check @Q_hermitian
#check @Q_idempotent
#check @Q_mul_eq_zero
#check @sum_Q
#check @sum_Q_top
#check @additive_orthogonality
#check @sameFiber_iff_reduce_eq
#check @liftMultiple_character
#check @ramanujan_eq
#check @fiber_card
#check @E_entry
#check @inverse_add_sqzero
#check @inverse_add_cubezero
#check @phase_linear_add
#check @phase_critical_quadratic
#check @hyperbolic_chart_forward
#check @hyperbolic_chart_backward
#check @hyperbolic_phase_sum
#check @hyperbolic_phase_difference
#check @centered_top_congruence
#check @digit_sum_cancels
#check @additive_digit_orthogonality
#check @mellin_gram
#check @multiplicative_digit_sum_cancels
#check @nontrivial_character_sum_zero
#check @imprimitive_mellin_zero
#check @hankel_mellin
#check @primitive_correlation_sum
#check @monomial_counting_energy
#check @valuationRootDifferenceSquare
#check @valuationReducedCongruence
#check @balancedReducedCongruence
#check @rootDifferenceRecoversLeft
#check @reducedBoxFiberCard
#check @pairedTraceMainTerm
#check @topDigitReduce
#check @topDigitOrthogonality
#check @topTwoDigitOrthogonality
#check @topDigitParamInjective
#check @topDigitWeightedExtraction
#check @evenSignedCycleFactor
#check @oddSignedCycleFactor
#check @firstMomentPairedRatio
#check @normalizationMomentPointwise
#check @normalizationMomentBootstrap
#check @normalizedSecondMomentError
#check @oddCycleSignGauge
#check @signedCycleMobiusInjective
#check @shortProductCongruenceIsEquality
#check @linearValuationCongruence
#check @stationary_linear_digit_sum
#check @stationary_quadratic_digit_sum
#check @quadratic_gauss_gram
#check @quadratic_gauss_normsq
#check @primitive_mellin_normsq
#check @square_root_lift_step
#check @square_root_unique_same_branch
#check @twisted_ratio_phase_shift
#check @multiplicative_residue_sum_cancels
#check @twisted_ratio_kernel_shift
#check @twisted_ratio_residue_zero
#check @standard_digit_nontrivial
#check @prime_digit_gauss_normsq
#check @rootMass_depth
#check @rootMass_conductor_p
#check @rootMass_trivial
#check @collisionPolynomial_shift_mod_sq
#check @collisionPolynomial_shift_mod_four
#check @short_product_separation
#check @cube_last_digit_obstruction
#check @cube_no_diagonal_collision
#check @cube_no_forbidden_dilation
#check @exists_nonsquare_dilation
#check @synchronous_root_square
#check @synchronous_half_obstruction
#check @cutoff_fourier_inversion
#check @cutoff_dilation_kills
#check @cube_dilation_fixes_nonunit
#check @cutoff_two_root_synthesis
#check @recovery_coefficient_mass_lower
#check @tensorEntry
#check @tensorEntry_multiply
#check @tensorEntry_projector
#check @mixture_transversal_entry
#check @mixed_recovery_requires_mass
#check @principalSlope
#check @principal_slope_difference
#check @principal_preserves_shell_phase
#check @principal_shell_depth
#check @principalAverage
#check @principalAverage_fixed
#check @principalAverage_eigen_zero
#check @principalAverage_absorb
#check @depth_projection_of_torus
#check @sphericalRightFactor_zero
#check @centeredCutoffWidth
#check @fixed_cutoff_dilation_support
#check @marchenkoPastur_two_normalization
#check @finite_cubic_3
#check @finite_cubic_5
#check @finite_cubic_7
#check @fiber_product
#check @fiber_tensor_projector
#check @fiberAverage_column_kernel
#check @fiberAverage_row_kernel
#check @middle_conductor_zero
#check @fiberAverage_transport
#check @crt_fiber_tensor
#check @mixedSlope_upper_eigen
#check @principal_slope_annihilator_iff
#check @principal_supported_mixed_invariant
#check @rootProjector_as_average
#check @root_compression
#check @root_compression_depth
#check @ClassicalDivisorGrowth
#check @SampledCutoffMassBound
#check @FixedWeylPowerSaving
#check @fiberCharacter_sum
#check @E_slopePhase_cutoff
#check @mixedSlope_E_cutoff
#check @principal_mixedSlope_E_invariant
#check @cube_root_polynomial_dvd
#check @cube_root_short_window_separation
#check @nonzero_square_difference_fiber
#check @zero_square_difference_fiber
#check @square_difference_divisor_budget
#check @balancedCompressionExponent

example (p k i j : ℕ) [NeZero (p ^ k)] :
    E p k i * E p k j = E p k (min i j) := E_mul p k i j

example (p k : ℕ) [NeZero (p ^ k)] :
    (∑ j ∈ Finset.range (k + 1), Q p k j) = 1 := sum_Q_top p k

example (n : ℕ) [NeZero n] (a : ZMod n) :
    (∑ x : ZMod n, ZMod.stdAddChar (a * x)) =
      if a = 0 then (n : ℂ) else 0 :=
  additive_orthogonality n a

example (m : ℕ) [NeZero m] (f : ZMod m → ℂ) (r : ZMod m) :
    (∑ b : ZMod m, cutoffCoefficient m f b * ZMod.stdAddChar (-(b * r))) = f r :=
  cutoff_fourier_inversion m f r

example (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ m : ZMod p, ∀ u : ZMod p, u ≠ 0 → ¬IsSquare (-32 * m * u ^ 4) :=
  exists_nonsquare_dilation hp

example {x : ℂ} {ε : ℝ} (a : ‖1 - x‖ ≤ ε) (b : ‖x‖ ≤ ε) : (1 / 2 : ℝ) ≤ ε :=
  synchronous_half_obstruction a b

end Signatures
#print axioms E_mul
#print axioms E_idempotent
#print axioms E_hermitian
#print axioms E_top
#print axioms Q_idempotent
#print axioms Q_mul_eq_zero
#print axioms sum_Q_top
#print axioms fiber_card
#print axioms E_entry
#print axioms additive_orthogonality
#print axioms ramanujan_eq
#print axioms phase_critical_quadratic
#print axioms stationary_linear_digit_sum
#print axioms stationary_quadratic_digit_sum
#print axioms square_root_lift_step
#print axioms hyperbolic_chart_backward
#print axioms mellin_gram
#print axioms primitive_mellin_normsq
#print axioms prime_digit_gauss_normsq
#print axioms monomial_counting_energy
#print axioms middle_conductor_zero
#print axioms rootMass_depth
#print axioms rootMass_conductor_p
#print axioms rootMass_trivial
#print axioms rootProjector_as_average
#print axioms root_compression
#print axioms root_compression_depth
#print axioms cube_no_diagonal_collision
#print axioms cube_no_forbidden_dilation
#print axioms exists_nonsquare_dilation
#print axioms cutoff_fourier_inversion
#print axioms fixed_cutoff_dilation_support
#print axioms cutoff_two_root_synthesis
#print axioms cutoff_scaled_mass
#print axioms recovery_coefficient_mass_lower
#print axioms synchronous_root_square
#print axioms synchronous_half_obstruction
#print axioms balancedReducedCongruence
#print axioms rootDifferenceRecoversLeft
#print axioms linearValuationCongruence
#print axioms shortProductCongruenceIsEquality
#print axioms topTwoDigitOrthogonality
#print axioms topDigitWeightedExtraction
#print axioms pairedTraceMainTerm
#print axioms normalizedSecondMomentError
#print axioms crtUnits_apply_val
#print axioms crt_fiber_tensor
#print axioms tensor_family_synthesis
#print axioms tensor_recovery_mass
#print axioms mixed_recovery_requires_mass
#print axioms principal_supported_mixed_invariant
#print axioms principalAverage_eigen_zero
#print axioms depth_projection_of_torus
#print axioms sphericalRightFactor_zero
#print axioms finite_cubic_3
#print axioms finite_cubic_5
#print axioms finite_cubic_7

#print axioms mixedSlope_E_cutoff
#print axioms principal_mixedSlope_E_invariant
#print axioms cube_root_short_window_separation
#print axioms square_difference_divisor_budget

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `FareyGoldbach.PrimePowerWeilCompressions
  let some owner := env.getModuleIdx? moduleName
    | throwError "Missing Paper 24 certificate module."
  let owned := env.constants.toList.filter fun (name, _) =>
    env.getModuleIdxFor? name == some owner
  let visible (name : Name) : Bool :=
    !(isPrivateName name || (privateToUserName name).isInternal)
  let publicDecls := owned.filter fun (name, _) => visible name
  let publicTheorems := publicDecls.filter fun (_, info) => info.isTheorem
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut found : List Name := []
  for (name, info) in owned do
    if info.isAxiom then
      throwError "Found a locally declared assumption at {name}."
    for dep in ← Lean.collectAxioms name do
      unless allowed.contains dep do
        throwError "Unexpected dependency {dep} at {name}."
      unless found.contains dep do
        found := dep :: found
  let ordered := allowed.filter found.contains
  unless ordered == allowed do
    throwError "Unexpected union of transitive dependencies {ordered}."
  logInfo m!"Paper 24 kernel audit: {publicDecls.length} public declarations, \
    {publicTheorems.length} public theorems, {owned.length} owned constants."
  logInfo m!"Paper 24 transitive dependencies: {ordered}"
