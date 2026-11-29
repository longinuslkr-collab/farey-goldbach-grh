import FareyGoldbach.OneSidedPrimeMarking

set_option autoImplicit false

/-! # Axiom audit for the one-sided prime marking certificate (17 public theorems). -/

-- Row sums and variance expansion
#print axioms FareyGoldbach.OneSidedPrimeMarking.offDiagonal_add_diagonal
#print axioms FareyGoldbach.OneSidedPrimeMarking.variance_expansion

-- Unique marking and row isolation
#print axioms FareyGoldbach.OneSidedPrimeMarking.unique_mark
#print axioms FareyGoldbach.OneSidedPrimeMarking.unique_rough_mark
#print axioms FareyGoldbach.OneSidedPrimeMarking.good_row_isolation
#print axioms FareyGoldbach.OneSidedPrimeMarking.good_row_discrepancy

-- Local singular-series averages and 2-adic normalization
#print axioms FareyGoldbach.OneSidedPrimeMarking.odd_slope_average
#print axioms FareyGoldbach.OneSidedPrimeMarking.even_target_average
#print axioms FareyGoldbach.OneSidedPrimeMarking.equal_odd_local_means
#print axioms FareyGoldbach.OneSidedPrimeMarking.two_adic_total
#print axioms FareyGoldbach.OneSidedPrimeMarking.local_rough_factor

-- Exponents and rough parity decomposition
#print axioms FareyGoldbach.OneSidedPrimeMarking.bettin_chandee_exponents
#print axioms FareyGoldbach.OneSidedPrimeMarking.log_constant_bound
#print axioms FareyGoldbach.OneSidedPrimeMarking.omegaCount_eq_one_iff_prime
#print axioms FareyGoldbach.OneSidedPrimeMarking.omegaCount_two_iff_semiprime
#print axioms FareyGoldbach.OneSidedPrimeMarking.rough_count_under_cube
#print axioms FareyGoldbach.OneSidedPrimeMarking.rough_weighted_parity_split
