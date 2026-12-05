import FareyGoldbach.PrimePowerWeilPointwise
import Lean

open Lean Elab Command
open FareyGoldbach.PrimePowerWeilPointwise

/-! # Independent kernel-facing audit for the Paper 24 pointwise extension -/

#check @FareyGoldbach.PrimePowerWeilPointwise.Triple
#check @FareyGoldbach.PrimePowerWeilPointwise.tripleSum
#check @FareyGoldbach.PrimePowerWeilPointwise.triples
#check @FareyGoldbach.PrimePowerWeilPointwise.tripleRep
#check @FareyGoldbach.PrimePowerWeilPointwise.energy3
#check @FareyGoldbach.PrimePowerWeilPointwise.threeCollisions
#check @FareyGoldbach.PrimePowerWeilPointwise.sixZero
#check @FareyGoldbach.PrimePowerWeilPointwise.energy3_eq_count
#check @FareyGoldbach.PrimePowerWeilPointwise.energy3_mono
#check @FareyGoldbach.PrimePowerWeilPointwise.energy3_eq_zero_count
#check @FareyGoldbach.PrimePowerWeilPointwise.mapTriple
#check @FareyGoldbach.PrimePowerWeilPointwise.tripleSum_map
#check @FareyGoldbach.PrimePowerWeilPointwise.mapTriple_mem_image
#check @FareyGoldbach.PrimePowerWeilPointwise.mapTriple_injOn
#check @FareyGoldbach.PrimePowerWeilPointwise.energy3_le_image_of_injOn
#check @FareyGoldbach.PrimePowerWeilPointwise.energy3_le_of_injOn
#check @FareyGoldbach.PrimePowerWeilPointwise.tripleRep_product
#check @FareyGoldbach.PrimePowerWeilPointwise.energy3_product
#check @FareyGoldbach.PrimePowerWeilPointwise.fourResidual
#check @FareyGoldbach.PrimePowerWeilPointwise.completePair
#check @FareyGoldbach.PrimePowerWeilPointwise.residualPair_two
#check @FareyGoldbach.PrimePowerWeilPointwise.PairedSixCode
#check @FareyGoldbach.PrimePowerWeilPointwise.pairedSix_count
#check @FareyGoldbach.PrimePowerWeilPointwise.pair_sums_zero_iff
#check @FareyGoldbach.PrimePowerWeilPointwise.pair_product_and_roots
#check @FareyGoldbach.PrimePowerWeilPointwise.fourResidual_even_polynomial
#check @FareyGoldbach.PrimePowerWeilPointwise.pairedSix_count_nat
#check @FareyGoldbach.PrimePowerWeilPointwise.wordPositive
#check @FareyGoldbach.PrimePowerWeilPointwise.labelsBag
#check @FareyGoldbach.PrimePowerWeilPointwise.SignedPairedWord
#check @FareyGoldbach.PrimePowerWeilPointwise.pairedSixCodeEquivWord
#check @FareyGoldbach.PrimePowerWeilPointwise.signedPairedWordFintype
#check @FareyGoldbach.PrimePowerWeilPointwise.pairedSignedWord_count
#check @FareyGoldbach.PrimePowerWeilPointwise.liftLinear
#check @FareyGoldbach.PrimePowerWeilPointwise.orbitLinear
#check @FareyGoldbach.PrimePowerWeilPointwise.orbitLinear_zmod_iff
#check @FareyGoldbach.PrimePowerWeilPointwise.orbitLinear_odd_prime_iff
#check @FareyGoldbach.PrimePowerWeilPointwise.orbitKernel
#check @FareyGoldbach.PrimePowerWeilPointwise.constantDirection
#check @FareyGoldbach.PrimePowerWeilPointwise.constantDirection_mem_orbitKernel
#check @FareyGoldbach.PrimePowerWeilPointwise.differenceMap
#check @FareyGoldbach.PrimePowerWeilPointwise.differenceMap_ker_iff
#check @FareyGoldbach.PrimePowerWeilPointwise.quotientCoordinates
#check @FareyGoldbach.PrimePowerWeilPointwise.quotientMatrix
#check @FareyGoldbach.PrimePowerWeilPointwise.quotientMatrix_mulVec
#check @FareyGoldbach.PrimePowerWeilPointwise.quotientMatrix_det
#check @FareyGoldbach.PrimePowerWeilPointwise.sixDimensionalBalance
#check @FareyGoldbach.PrimePowerWeilPointwise.fiveDimensionalBalance
#check @FareyGoldbach.PrimePowerWeilPointwise.lowHeightEstimate
#check @FareyGoldbach.PrimePowerWeilPointwise.middleHeightEstimate
#check @FareyGoldbach.PrimePowerWeilPointwise.highHeightEstimate
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseSavingRpow
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseSavingExponents
#check @FareyGoldbach.PrimePowerWeilPointwise.PerfectPairing
#check @FareyGoldbach.PrimePowerWeilPointwise.weighted_cubic_holder
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwise_ofRealHom_apply
#check @FareyGoldbach.PrimePowerWeilPointwise.pairingFourier
#check @FareyGoldbach.PrimePowerWeilPointwise.tripleMass
#check @FareyGoldbach.PrimePowerWeilPointwise.tripleMass_norm_le
#check @FareyGoldbach.PrimePowerWeilPointwise.tripleRep_sum_cast
#check @FareyGoldbach.PrimePowerWeilPointwise.multiplicative_kernel_cube
#check @FareyGoldbach.PrimePowerWeilPointwise.pairing_fourier_cube
#check @FareyGoldbach.PrimePowerWeilPointwise.pairing_parseval_complex
#check @FareyGoldbach.PrimePowerWeilPointwise.norm_sq_cast_eq_mul_star
#check @FareyGoldbach.PrimePowerWeilPointwise.pairing_parseval
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwise_fourier_sixth_le_energy3
#check @FareyGoldbach.PrimePowerWeilPointwise.cubeRotation
#check @FareyGoldbach.PrimePowerWeilPointwise.cubeRotation_norm_le
#check @FareyGoldbach.PrimePowerWeilPointwise.cubeRotation_mul_cube
#check @FareyGoldbach.PrimePowerWeilPointwise.pairingSum
#check @FareyGoldbach.PrimePowerWeilPointwise.flat_pairing_ninth
#check @FareyGoldbach.PrimePowerWeilPointwise.flat_normalized_pairing_ninth
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot_nonneg_of_nonneg
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot_pos
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot_pow
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot_mono
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseHolderConstant
#check @FareyGoldbach.PrimePowerWeilPointwise.flat_pairing_root_ambient
#check @FareyGoldbach.PrimePowerWeilPointwise.pairing_scale_div
#check @FareyGoldbach.PrimePowerWeilPointwise.bounded_pairing_root_ambient
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseLow
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseHigh
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseLow_subset
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseHigh_subset
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseHigh_root_shrink
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseHigh_card_lt
#check @FareyGoldbach.PrimePowerWeilPointwise.pairing_truncate
#check @FareyGoldbach.PrimePowerWeilPointwise.pairing_root_arbitrary
#check @FareyGoldbach.PrimePowerWeilPointwise.pairing_ninth_le_const
#check @FareyGoldbach.PrimePowerWeilPointwise.PerfectPairing.product
#check @FareyGoldbach.PrimePowerWeilPointwise.zmodPairing
#check @FareyGoldbach.PrimePowerWeilPointwise.PerfectPairing.rightTransform
#check @FareyGoldbach.PrimePowerWeilPointwise.swapFactors
#check @FareyGoldbach.PrimePowerWeilPointwise.highPhasePairing
#check @FareyGoldbach.PrimePowerWeilPointwise.lowPhasePairing
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseForm
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseWeight
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseWeight_product
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwiseForm_product
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwise_ninth_of_uniform
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwise_ninth
#check @FareyGoldbach.PrimePowerWeilPointwise.normalizedPointwiseForm
#check @FareyGoldbach.PrimePowerWeilPointwise.normalized_pointwise_ninth
#check @FareyGoldbach.PrimePowerWeilPointwise.unitWeylMatrix
#check @FareyGoldbach.PrimePowerWeilPointwise.unitWeylMatrix_one
#check @FareyGoldbach.PrimePowerWeilPointwise.cubic_isUnit_iff
#check @FareyGoldbach.PrimePowerWeilPointwise.countingMass
#check @FareyGoldbach.PrimePowerWeilPointwise.countingMass_nonneg
#check @FareyGoldbach.PrimePowerWeilPointwise.countingMass_smul
#check @FareyGoldbach.PrimePowerWeilPointwise.countingMass_star
#check @FareyGoldbach.PrimePowerWeilPointwise.countingMass_eq_zero
#check @FareyGoldbach.PrimePowerWeilPointwise.matrixTest
#check @FareyGoldbach.PrimePowerWeilPointwise.matrixTest_smul
#check @FareyGoldbach.PrimePowerWeilPointwise.matrixTest_self
#check @FareyGoldbach.PrimePowerWeilPointwise.matrix_counting_bound_of_tests
#check @FareyGoldbach.PrimePowerWeilPointwise.AllUnitWeylBoundAt
#check @FareyGoldbach.PrimePowerWeilPointwise.AllUnitWeylPowerSaving
#check @FareyGoldbach.PrimePowerWeilPointwise.allUnit_implies_fixed
#check @FareyGoldbach.PrimePowerWeilPointwise.HighPhaseSpace
#check @FareyGoldbach.PrimePowerWeilPointwise.LowPhaseSpace
#check @FareyGoldbach.PrimePowerWeilPointwise.CommonPhaseSpace
#check @FareyGoldbach.PrimePowerWeilPointwise.projectHigh
#check @FareyGoldbach.PrimePowerWeilPointwise.projectLow
#check @FareyGoldbach.PrimePowerWeilPointwise.highPhaseSpace_card
#check @FareyGoldbach.PrimePowerWeilPointwise.lowPhaseSpace_card
#check @FareyGoldbach.PrimePowerWeilPointwise.signedLift
#check @FareyGoldbach.PrimePowerWeilPointwise.signedLift_counting_contraction
#check @FareyGoldbach.PrimePowerWeilPointwise.branch_ninth_to_norm
#check @FareyGoldbach.PrimePowerWeilPointwise.pointwise_rescale
#check @FareyGoldbach.PrimePowerWeilPointwise.ProjectedPhaseBranch
#check @FareyGoldbach.PrimePowerWeilPointwise.PointwiseSquareClass
#check @FareyGoldbach.PrimePowerWeilPointwise.ProjectedPhaseBranch.test
#check @FareyGoldbach.PrimePowerWeilPointwise.PointwiseSquareClass.test
#check @FareyGoldbach.PrimePowerWeilPointwise.Theorem7EnergyInputs
#check @FareyGoldbach.PrimePowerWeilPointwise.projectedPhaseBranch_test_bound
#check @FareyGoldbach.PrimePowerWeilPointwise.Theorem7EnergyInputs.at_exponent
#check @FareyGoldbach.PrimePowerWeilPointwise.Theorem7EnergyInputs.implies_allUnit
#check @FareyGoldbach.PrimePowerWeilPointwise.theorem7_algebraic_seven_halves
#check @FareyGoldbach.PrimePowerWeilPointwise.theorem7_weil_seventeen_fifths

#print axioms FareyGoldbach.PrimePowerWeilPointwise.Triple
#print axioms FareyGoldbach.PrimePowerWeilPointwise.tripleSum
#print axioms FareyGoldbach.PrimePowerWeilPointwise.triples
#print axioms FareyGoldbach.PrimePowerWeilPointwise.tripleRep
#print axioms FareyGoldbach.PrimePowerWeilPointwise.energy3
#print axioms FareyGoldbach.PrimePowerWeilPointwise.threeCollisions
#print axioms FareyGoldbach.PrimePowerWeilPointwise.sixZero
#print axioms FareyGoldbach.PrimePowerWeilPointwise.energy3_eq_count
#print axioms FareyGoldbach.PrimePowerWeilPointwise.energy3_mono
#print axioms FareyGoldbach.PrimePowerWeilPointwise.energy3_eq_zero_count
#print axioms FareyGoldbach.PrimePowerWeilPointwise.mapTriple
#print axioms FareyGoldbach.PrimePowerWeilPointwise.tripleSum_map
#print axioms FareyGoldbach.PrimePowerWeilPointwise.mapTriple_mem_image
#print axioms FareyGoldbach.PrimePowerWeilPointwise.mapTriple_injOn
#print axioms FareyGoldbach.PrimePowerWeilPointwise.energy3_le_image_of_injOn
#print axioms FareyGoldbach.PrimePowerWeilPointwise.energy3_le_of_injOn
#print axioms FareyGoldbach.PrimePowerWeilPointwise.tripleRep_product
#print axioms FareyGoldbach.PrimePowerWeilPointwise.energy3_product
#print axioms FareyGoldbach.PrimePowerWeilPointwise.fourResidual
#print axioms FareyGoldbach.PrimePowerWeilPointwise.completePair
#print axioms FareyGoldbach.PrimePowerWeilPointwise.residualPair_two
#print axioms FareyGoldbach.PrimePowerWeilPointwise.PairedSixCode
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairedSix_count
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pair_sums_zero_iff
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pair_product_and_roots
#print axioms FareyGoldbach.PrimePowerWeilPointwise.fourResidual_even_polynomial
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairedSix_count_nat
#print axioms FareyGoldbach.PrimePowerWeilPointwise.wordPositive
#print axioms FareyGoldbach.PrimePowerWeilPointwise.labelsBag
#print axioms FareyGoldbach.PrimePowerWeilPointwise.SignedPairedWord
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairedSixCodeEquivWord
#print axioms FareyGoldbach.PrimePowerWeilPointwise.signedPairedWordFintype
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairedSignedWord_count
#print axioms FareyGoldbach.PrimePowerWeilPointwise.liftLinear
#print axioms FareyGoldbach.PrimePowerWeilPointwise.orbitLinear
#print axioms FareyGoldbach.PrimePowerWeilPointwise.orbitLinear_zmod_iff
#print axioms FareyGoldbach.PrimePowerWeilPointwise.orbitLinear_odd_prime_iff
#print axioms FareyGoldbach.PrimePowerWeilPointwise.orbitKernel
#print axioms FareyGoldbach.PrimePowerWeilPointwise.constantDirection
#print axioms FareyGoldbach.PrimePowerWeilPointwise.constantDirection_mem_orbitKernel
#print axioms FareyGoldbach.PrimePowerWeilPointwise.differenceMap
#print axioms FareyGoldbach.PrimePowerWeilPointwise.differenceMap_ker_iff
#print axioms FareyGoldbach.PrimePowerWeilPointwise.quotientCoordinates
#print axioms FareyGoldbach.PrimePowerWeilPointwise.quotientMatrix
#print axioms FareyGoldbach.PrimePowerWeilPointwise.quotientMatrix_mulVec
#print axioms FareyGoldbach.PrimePowerWeilPointwise.quotientMatrix_det
#print axioms FareyGoldbach.PrimePowerWeilPointwise.sixDimensionalBalance
#print axioms FareyGoldbach.PrimePowerWeilPointwise.fiveDimensionalBalance
#print axioms FareyGoldbach.PrimePowerWeilPointwise.lowHeightEstimate
#print axioms FareyGoldbach.PrimePowerWeilPointwise.middleHeightEstimate
#print axioms FareyGoldbach.PrimePowerWeilPointwise.highHeightEstimate
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseSavingRpow
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseSavingExponents
#print axioms FareyGoldbach.PrimePowerWeilPointwise.PerfectPairing
#print axioms FareyGoldbach.PrimePowerWeilPointwise.weighted_cubic_holder
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwise_ofRealHom_apply
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairingFourier
#print axioms FareyGoldbach.PrimePowerWeilPointwise.tripleMass
#print axioms FareyGoldbach.PrimePowerWeilPointwise.tripleMass_norm_le
#print axioms FareyGoldbach.PrimePowerWeilPointwise.tripleRep_sum_cast
#print axioms FareyGoldbach.PrimePowerWeilPointwise.multiplicative_kernel_cube
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairing_fourier_cube
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairing_parseval_complex
#print axioms FareyGoldbach.PrimePowerWeilPointwise.norm_sq_cast_eq_mul_star
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairing_parseval
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwise_fourier_sixth_le_energy3
#print axioms FareyGoldbach.PrimePowerWeilPointwise.cubeRotation
#print axioms FareyGoldbach.PrimePowerWeilPointwise.cubeRotation_norm_le
#print axioms FareyGoldbach.PrimePowerWeilPointwise.cubeRotation_mul_cube
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairingSum
#print axioms FareyGoldbach.PrimePowerWeilPointwise.flat_pairing_ninth
#print axioms FareyGoldbach.PrimePowerWeilPointwise.flat_normalized_pairing_ninth
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot_nonneg_of_nonneg
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot_pos
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot_pow
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseRoot_mono
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseHolderConstant
#print axioms FareyGoldbach.PrimePowerWeilPointwise.flat_pairing_root_ambient
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairing_scale_div
#print axioms FareyGoldbach.PrimePowerWeilPointwise.bounded_pairing_root_ambient
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseLow
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseHigh
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseLow_subset
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseHigh_subset
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseHigh_root_shrink
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseHigh_card_lt
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairing_truncate
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairing_root_arbitrary
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pairing_ninth_le_const
#print axioms FareyGoldbach.PrimePowerWeilPointwise.PerfectPairing.product
#print axioms FareyGoldbach.PrimePowerWeilPointwise.zmodPairing
#print axioms FareyGoldbach.PrimePowerWeilPointwise.PerfectPairing.rightTransform
#print axioms FareyGoldbach.PrimePowerWeilPointwise.swapFactors
#print axioms FareyGoldbach.PrimePowerWeilPointwise.highPhasePairing
#print axioms FareyGoldbach.PrimePowerWeilPointwise.lowPhasePairing
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseForm
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseWeight
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseWeight_product
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwiseForm_product
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwise_ninth_of_uniform
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwise_ninth
#print axioms FareyGoldbach.PrimePowerWeilPointwise.normalizedPointwiseForm
#print axioms FareyGoldbach.PrimePowerWeilPointwise.normalized_pointwise_ninth
#print axioms FareyGoldbach.PrimePowerWeilPointwise.unitWeylMatrix
#print axioms FareyGoldbach.PrimePowerWeilPointwise.unitWeylMatrix_one
#print axioms FareyGoldbach.PrimePowerWeilPointwise.cubic_isUnit_iff
#print axioms FareyGoldbach.PrimePowerWeilPointwise.countingMass
#print axioms FareyGoldbach.PrimePowerWeilPointwise.countingMass_nonneg
#print axioms FareyGoldbach.PrimePowerWeilPointwise.countingMass_smul
#print axioms FareyGoldbach.PrimePowerWeilPointwise.countingMass_star
#print axioms FareyGoldbach.PrimePowerWeilPointwise.countingMass_eq_zero
#print axioms FareyGoldbach.PrimePowerWeilPointwise.matrixTest
#print axioms FareyGoldbach.PrimePowerWeilPointwise.matrixTest_smul
#print axioms FareyGoldbach.PrimePowerWeilPointwise.matrixTest_self
#print axioms FareyGoldbach.PrimePowerWeilPointwise.matrix_counting_bound_of_tests
#print axioms FareyGoldbach.PrimePowerWeilPointwise.AllUnitWeylBoundAt
#print axioms FareyGoldbach.PrimePowerWeilPointwise.AllUnitWeylPowerSaving
#print axioms FareyGoldbach.PrimePowerWeilPointwise.allUnit_implies_fixed
#print axioms FareyGoldbach.PrimePowerWeilPointwise.HighPhaseSpace
#print axioms FareyGoldbach.PrimePowerWeilPointwise.LowPhaseSpace
#print axioms FareyGoldbach.PrimePowerWeilPointwise.CommonPhaseSpace
#print axioms FareyGoldbach.PrimePowerWeilPointwise.projectHigh
#print axioms FareyGoldbach.PrimePowerWeilPointwise.projectLow
#print axioms FareyGoldbach.PrimePowerWeilPointwise.highPhaseSpace_card
#print axioms FareyGoldbach.PrimePowerWeilPointwise.lowPhaseSpace_card
#print axioms FareyGoldbach.PrimePowerWeilPointwise.signedLift
#print axioms FareyGoldbach.PrimePowerWeilPointwise.signedLift_counting_contraction
#print axioms FareyGoldbach.PrimePowerWeilPointwise.branch_ninth_to_norm
#print axioms FareyGoldbach.PrimePowerWeilPointwise.pointwise_rescale
#print axioms FareyGoldbach.PrimePowerWeilPointwise.ProjectedPhaseBranch
#print axioms FareyGoldbach.PrimePowerWeilPointwise.PointwiseSquareClass
#print axioms FareyGoldbach.PrimePowerWeilPointwise.ProjectedPhaseBranch.test
#print axioms FareyGoldbach.PrimePowerWeilPointwise.PointwiseSquareClass.test
#print axioms FareyGoldbach.PrimePowerWeilPointwise.Theorem7EnergyInputs
#print axioms FareyGoldbach.PrimePowerWeilPointwise.projectedPhaseBranch_test_bound
#print axioms FareyGoldbach.PrimePowerWeilPointwise.Theorem7EnergyInputs.at_exponent
#print axioms FareyGoldbach.PrimePowerWeilPointwise.Theorem7EnergyInputs.implies_allUnit
#print axioms FareyGoldbach.PrimePowerWeilPointwise.theorem7_algebraic_seven_halves
#print axioms FareyGoldbach.PrimePowerWeilPointwise.theorem7_weil_seventeen_fifths

example (D : Theorem7EnergyInputs (1 / 2)) :
    AllUnitWeylBoundAt (1 / 18) (4 * (1 + D.C₀)) :=
  (theorem7_algebraic_seven_halves D).1

example (D : Theorem7EnergyInputs (3 / 5)) :
    AllUnitWeylBoundAt (1 / 15) (4 * (1 + D.C₀)) :=
  (theorem7_weil_seventeen_fifths D).1

example (D : Theorem7EnergyInputs (1 / 2)) :
    FareyGoldbach.PrimePowerWeilCompressions.FixedWeylPowerSaving :=
  (theorem7_algebraic_seven_halves D).2.2

example (D : Theorem7EnergyInputs (3 / 5)) :
    FareyGoldbach.PrimePowerWeilCompressions.FixedWeylPowerSaving :=
  (theorem7_weil_seventeen_fifths D).2.2

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `FareyGoldbach.PrimePowerWeilPointwise
  let some moduleIdx := env.getModuleIdx? root
    | throwError "The pointwise module is missing from the imported environment."
  let explicitNames := [
    "Triple", "tripleSum", "triples", "tripleRep",
    "energy3", "threeCollisions", "sixZero", "energy3_eq_count",
    "energy3_mono", "energy3_eq_zero_count", "mapTriple", "tripleSum_map",
    "mapTriple_mem_image", "mapTriple_injOn", "energy3_le_image_of_injOn", "energy3_le_of_injOn",
    "tripleRep_product", "energy3_product", "fourResidual", "completePair",
    "residualPair_two", "PairedSixCode", "pairedSix_count", "pair_sums_zero_iff",
    "pair_product_and_roots", "fourResidual_even_polynomial", "pairedSix_count_nat", "wordPositive",
    "labelsBag", "SignedPairedWord", "pairedSixCodeEquivWord", "signedPairedWordFintype",
    "pairedSignedWord_count", "liftLinear", "orbitLinear", "orbitLinear_zmod_iff",
    "orbitLinear_odd_prime_iff", "orbitKernel", "constantDirection", "constantDirection_mem_orbitKernel",
    "differenceMap", "differenceMap_ker_iff", "quotientCoordinates", "quotientMatrix",
    "quotientMatrix_mulVec", "quotientMatrix_det", "sixDimensionalBalance", "fiveDimensionalBalance",
    "lowHeightEstimate", "middleHeightEstimate", "highHeightEstimate", "pointwiseSavingRpow",
    "pointwiseSavingExponents", "PerfectPairing", "weighted_cubic_holder", "pointwise_ofRealHom_apply",
    "pairingFourier", "tripleMass", "tripleMass_norm_le", "tripleRep_sum_cast",
    "multiplicative_kernel_cube", "pairing_fourier_cube", "pairing_parseval_complex", "norm_sq_cast_eq_mul_star",
    "pairing_parseval", "pointwise_fourier_sixth_le_energy3", "cubeRotation", "cubeRotation_norm_le",
    "cubeRotation_mul_cube", "pairingSum", "flat_pairing_ninth", "flat_normalized_pairing_ninth",
    "pointwiseRoot", "pointwiseRoot_nonneg_of_nonneg", "pointwiseRoot_pos", "pointwiseRoot_pow",
    "pointwiseRoot_mono", "pointwiseHolderConstant", "flat_pairing_root_ambient", "pairing_scale_div",
    "bounded_pairing_root_ambient", "pointwiseLow", "pointwiseHigh", "pointwiseLow_subset",
    "pointwiseHigh_subset", "pointwiseHigh_root_shrink", "pointwiseHigh_card_lt", "pairing_truncate",
    "pairing_root_arbitrary", "pairing_ninth_le_const", "PerfectPairing.product", "zmodPairing",
    "PerfectPairing.rightTransform", "swapFactors", "highPhasePairing", "lowPhasePairing",
    "pointwiseForm", "pointwiseWeight", "pointwiseWeight_product", "pointwiseForm_product",
    "pointwise_ninth_of_uniform", "pointwise_ninth", "normalizedPointwiseForm", "normalized_pointwise_ninth",
    "unitWeylMatrix", "unitWeylMatrix_one", "cubic_isUnit_iff", "countingMass",
    "countingMass_nonneg", "countingMass_smul", "countingMass_star", "countingMass_eq_zero",
    "matrixTest", "matrixTest_smul", "matrixTest_self", "matrix_counting_bound_of_tests",
    "AllUnitWeylBoundAt", "AllUnitWeylPowerSaving", "allUnit_implies_fixed", "HighPhaseSpace",
    "LowPhaseSpace", "CommonPhaseSpace", "projectHigh", "projectLow",
    "highPhaseSpace_card", "lowPhaseSpace_card", "signedLift", "signedLift_counting_contraction",
    "branch_ninth_to_norm", "pointwise_rescale", "ProjectedPhaseBranch", "PointwiseSquareClass",
    "ProjectedPhaseBranch.test", "PointwiseSquareClass.test", "Theorem7EnergyInputs", "projectedPhaseBranch_test_bound",
    "Theorem7EnergyInputs.at_exponent", "Theorem7EnergyInputs.implies_allUnit", "theorem7_algebraic_seven_halves", "theorem7_weil_seventeen_fifths"
  ]
  let owned := env.constants.toList.filter fun (name, _) => env.getModuleIdxFor? name == some moduleIdx
  let mut theoremCount : Nat := 0
  for key in explicitNames do
    let name := (key.splitOn ".").foldl Name.str root
    let some info := env.find? name
      | throwError "Missing explicit declaration {name}."
    unless env.getModuleIdxFor? name == some moduleIdx && !isPrivateName name do
      throwError "Unexpected ownership or visibility for {name}."
    if info.isTheorem then
      theoremCount := theoremCount + 1
  unless theoremCount == 87 do
    throwError "The public theorem count changed to {theoremCount}."
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : List Name := []
  for (name, info) in owned do
    if info.isAxiom then
      throwError "Unproved local declaration {name}."
    for dep in ← Lean.collectAxioms name do
      unless allowed.contains dep do
        throwError "Dependency {dep} is not permitted for {name}."
      unless seen.contains dep do
        seen := dep :: seen
  let used := allowed.filter seen.contains
  logInfo m!"Pointwise audit: {explicitNames.length} explicit public declarations and {theoremCount} explicit public theorems."
  logInfo m!"Transitive dependencies for all {owned.length} owned constants: {used}."
