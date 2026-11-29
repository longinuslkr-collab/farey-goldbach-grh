import FareyGoldbach.MoebiusTwistedMoment

set_option autoImplicit false

-- Möbius convolution
#print axioms MoebiusTwistedMoment.above_mul_above_eq_zero
#print axioms MoebiusTwistedMoment.moebius_truncation

-- Gcd splitting and factor sizes
#print axioms MoebiusTwistedMoment.gcd_factor_split
#print axioms MoebiusTwistedMoment.cancel_two_gcd_factors
#print axioms MoebiusTwistedMoment.triple_grouping
#print axioms MoebiusTwistedMoment.triple_grouping_max
#print axioms MoebiusTwistedMoment.triple_grouping_equal

-- Feasibility and the cutoff in equation (4)
#print axioms MoebiusTwistedMoment.cutoff_feasible
#print axioms MoebiusTwistedMoment.feasible_iff
#print axioms MoebiusTwistedMoment.feasible_isLUB
#print axioms MoebiusTwistedMoment.saving_pos
#print axioms MoebiusTwistedMoment.savingAt_le_one_thousandth

-- Rational benchmark and record increment
#print axioms MoebiusTwistedMoment.benchmark
#print axioms MoebiusTwistedMoment.record_increment

-- Hard-block and parity estimates
#print axioms MoebiusTwistedMoment.reverse_mixed_exponent_lt
#print axioms MoebiusTwistedMoment.reverse_ks_over_u_exponent_neg
#print axioms MoebiusTwistedMoment.forward_ks_over_u_exponent_neg
#print axioms MoebiusTwistedMoment.ks_over_u_exponents_with_boundary
#print axioms MoebiusTwistedMoment.forward_error_rows_le
#print axioms MoebiusTwistedMoment.smooth_error_rows_lt
#print axioms MoebiusTwistedMoment.weil_exponent_lt_iff
#print axioms MoebiusTwistedMoment.cutoff_weil_exponent_lt
#print axioms MoebiusTwistedMoment.benchmark_weil_exponent_lt
#print axioms MoebiusTwistedMoment.smooth_rows_below_second
#print axioms MoebiusTwistedMoment.savingAt_eq_first_two
#print axioms MoebiusTwistedMoment.parity_residue_balance
#print axioms MoebiusTwistedMoment.hard_block_budget

-- Sharp-cutoff edge width
#print axioms MoebiusTwistedMoment.exists_edge_width
