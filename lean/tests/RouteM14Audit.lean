import FareyGoldbach.ModP2Seesaw

/-! # Paper 14 finite certificate audit -/

open Lean Elab Command

#check FareyGoldbach.ModP2Seesaw.KatzEvenKloostermanBound
#check FareyGoldbach.ModP2Seesaw.geom_kloosterman_stationary
#check FareyGoldbach.ModP2Seesaw.geom_two_plane_kernel
#check FareyGoldbach.ModP2Seesaw.unitSlot_orthonormal
#check FareyGoldbach.ModP2Seesaw.T
#check FareyGoldbach.ModP2Seesaw.unitDigitFourier_apply
#check FareyGoldbach.ModP2Seesaw.oddSupport_inversionCost
#check FareyGoldbach.ModP2Seesaw.digitFourierOnFibres_apply
#check FareyGoldbach.ModP2Seesaw.sameSignFrequency_match
#check FareyGoldbach.ModP2Seesaw.unitaryMonomial_apply
#check FareyGoldbach.ModP2Seesaw.pairedEvenLift_convolution
#check FareyGoldbach.ModP2Seesaw.highDigit_mass_singleLift
#check FareyGoldbach.ModP2Seesaw.bessel_rootKernel_primitive
#check FareyGoldbach.ModP2Seesaw.bessel_conductorOneLow_constant
#check FareyGoldbach.ModP2Seesaw.bessel_conductorOneLow_sum_zero
#check FareyGoldbach.ModP2Seesaw.modP2_shortCompression_bound
#check FareyGoldbach.ModP2Seesaw.modP2_elementary_shortCompression_bound
#check FareyGoldbach.ModP2Seesaw.inversionCost_ge
#check FareyGoldbach.ModP2Seesaw.highInversion_exact

#check FareyGoldbach.ModP2Seesaw.concreteT_entry_kloosterman
#check FareyGoldbach.ModP2Seesaw.Pi_0_slotSupportProjection_norm_le
#check FareyGoldbach.ModP2Seesaw.bessel_primitive_compression_eq_Pi_hi
#check FareyGoldbach.ModP2Seesaw.concrete_short_of_evenSpectrum
#check FareyGoldbach.ModP2Seesaw.oddShortUnitSlots_fibre_card_le

#print axioms FareyGoldbach.ModP2Seesaw.concreteT_digit_kernel_phase
#print axioms FareyGoldbach.ModP2Seesaw.digitConjugate_entry
#print axioms FareyGoldbach.ModP2Seesaw.concrete_T_split
#print axioms FareyGoldbach.ModP2Seesaw.concrete_T_blocks_orthogonal
#print axioms FareyGoldbach.ModP2Seesaw.concrete_highDigit_finrank
#print axioms FareyGoldbach.ModP2Seesaw.concrete_highDigitModel_eq_scaled_unitary
#print axioms FareyGoldbach.ModP2Seesaw.concrete_T_hi_singular
#print axioms FareyGoldbach.ModP2Seesaw.concrete_T_hi_inverse_singular
#print axioms FareyGoldbach.ModP2Seesaw.concrete_zeroDigitModel_eq_lowRoot
#print axioms FareyGoldbach.ModP2Seesaw.lowRootCLM_squareFibrePull
#print axioms FareyGoldbach.ModP2Seesaw.concrete_T_0_norm_le_of_Katz
#print axioms FareyGoldbach.ModP2Seesaw.concrete_T_0_norm_le_trivial
#print axioms FareyGoldbach.ModP2Seesaw.concrete_shortCompression_bound
#print axioms FareyGoldbach.ModP2Seesaw.concrete_fullShortCompression_bound
#print axioms FareyGoldbach.ModP2Seesaw.concrete_oddShortCompression_bound
#print axioms FareyGoldbach.ModP2Seesaw.concrete_elementary_shortCompression_bound
#print axioms FareyGoldbach.ModP2Seesaw.concrete_oddShortRestricted_bound
#print axioms FareyGoldbach.ModP2Seesaw.concrete_oddShort_inversionCost
#print axioms FareyGoldbach.ModP2Seesaw.concrete_highInversion_exact
#print axioms FareyGoldbach.ModP2Seesaw.U_b_slot_compression
#print axioms FareyGoldbach.ModP2Seesaw.U_primitive_slot_intertwine
#print axioms FareyGoldbach.ModP2Seesaw.U_primitive_slot_norm_sq
#print axioms FareyGoldbach.ModP2Seesaw.concrete_primitive_fourier_pairing
#print axioms FareyGoldbach.ModP2Seesaw.concrete_primitive_slot_compression

run_cmd do
  let env ← getEnv
  let prefixName := `FareyGoldbach.ModP2Seesaw
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := env.constants.toList.filter fun (n, c) =>
    prefixName.isPrefixOf n && !n.isInternal && c.isTheorem
  if declarations.isEmpty then
    throwError "Paper 14 has no public theorems to audit."
  for (n, _) in declarations do
    let axioms ← Lean.collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError m!"{n} depends on an unexpected axiom {a}"
  logInfo m!"Audited {declarations.length} public Paper 14 theorems."
