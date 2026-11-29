import FareyGoldbach.Defs
import FareyGoldbach.DirichletRatios

set_option autoImplicit false

open FareyGoldbach.DirichletRatios

example : DirichletGRHInput ↔ FareyGoldbach.DirichletGRH := Iff.rfl

example (discrepancy error : ℕ → ℂ) (eta : ℝ) :
    ScalarTransferSpec discrepancy error eta ↔
      (FareyGoldbach.DirichletGRH → 0 < eta → eta < 1 / 16 →
        ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧
          ∀ q : ℕ, q.Prime → Odd q →
            ‖discrepancy q -
              (((q : ℂ) - 2) / ((q : ℂ) - 1)) *
              (((2 * (q : ℝ)) ^ (1 + 2 * eta) : ℝ) : ℂ) * error q‖
              ≤ K * (q : ℝ) ^ (1 / 2 + eta + eps)) :=
  Iff.rfl

#print axioms parity_count_sum
#print axioms parity_orthogonality
#print axioms parity_count
#print axioms even_primitive_empty_three
#print axioms diagonal_unique
#print axioms local_factor_numerator
#print axioms local_factorization
#print axioms finite_factorization
#print axioms direct_cancel_local
#print axioms degenerate_swap
#print axioms gamma_reflection
#print axioms reflected_pole_arguments
#print axioms pole_residue_sum
#print axioms distinct_pole_residue_sum
#print axioms reciprocal_zeta_at_one
#print axioms coalesced_pole_division
#print axioms hyperbolic_balance
#print axioms rectangular_balance
#print axioms merged_balance
#print axioms rectangular_balance_iff_cutoff
#print axioms rectangular_cutoff_lt_hyperbolic
#print axioms rectangular_saving_lt_hyperbolic
#print axioms interpolation_gap
#print axioms interpolation_exponent
#print axioms scalar_threshold
#print axioms scalar_transfer_spec_of_identity
#print axioms scalar_transfer_power_saving
#print axioms goldbach_power_saving
