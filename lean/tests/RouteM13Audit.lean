module

import all FareyGoldbach.Spectral3422
import Lean.Util.CollectAxioms

set_option autoImplicit false

/-! # Route M · Paper 13 finite certificate audit

These checks locate the theorem groups of Appendix A. The final command audits the
whole imported module, including private declarations and generated theorem constants.
-/

/-! ## Region geometry and symmetric increment -/

#check Spectral3422.closed3422_iff_convexHull_vertices
#check Spectral3422.closure_directed3422
#check Spectral3422.product_lp_identity
#check Spectral3422.product_supremum
#check Spectral3422.beyond_nine_eighths
#check Spectral3422.outer_wall_isLUB
#check Spectral3422.closure_directed_union_six_vertices
#check Spectral3422.directed_union_frontier_segments
#check Spectral3422.directed_increment
#check Spectral3422.gain_includes_nine_eighths_boundary
#check Spectral3422.symmetric_gain_eq
#check Spectral3422.gain_disjoint_swap
#check Spectral3422.sum_sup_symmetric_union

/-! ## Ten-coordinate ledger and branch guards -/

#check SpectralNineEighths.ExactBlock
#check SpectralNineEighths.packet_conductor_divisibilities
#check Spectral3422.low_density_identity
#check Spectral3422.old_density_le_diag
#check Spectral3422.low_old_density_deficits
#check Spectral3422.corrected_lift_identity
#check Spectral3422.high_lift_plus_j
#check Spectral3422.lift_plus_j_zero_fibre
#check Spectral3422.high_density_actual_spacing
#check Spectral3422.high_small_lift
#check Spectral3422.high_small_fixed_margin
#check Spectral3422.nonunit_cut_margins
#check Spectral3422.active_j_lower
#check Spectral3422.physical_margin
#check Spectral3422.physical_conductor_packet
#check Spectral3422.small_hecke_nonnegative
#check Spectral3422.original_index_ratio_7_11
#check Spectral3422.original_index_ratio_padded
#check Spectral3422.original_index_separation

/-! ## Routing and the seventeen contribution rows -/

#check Spectral3422.AnalyticRoute
#check Spectral3422.exhaustive_case_routing
#check Spectral3422.case_routing_equalities
#check Spectral3422.route_small_hecke_density
#check Spectral3422.small_hecke_actual_density
#check Spectral3422.hecke_cutoff_equiv
#check Spectral3422.small_hecke_cutoff_density
#check Spectral3422.whole_far_layer_packet_irrelevant
#check Spectral3422.row_vertex_table
#check Spectral3422.signed_primary_deficits
#check Spectral3422.conductor_progression_deficits
#check Spectral3422.inverse_tail_deficits
#check Spectral3422.retained_exact_row_bound
#check Spectral3422.routed_exact_row_bound

/-! ## Contraction, parent cut, inward strip and padding -/

#check Spectral3422.affine_contracts
#check Spectral3422.diag_contracts
#check Spectral3422.opt_clearance_contracts
#check Spectral3422.switch_width
#check Spectral3422.choose_parent_switch
#check Spectral3422.switch_survives_subblocks
#check Spectral3422.edge_switch_endpoints
#check Spectral3422.edge_cut_range
#check Spectral3422.edge_inward_rows_le_neg_four_eta
#check Spectral3422.raw_row_lipschitz
#check Spectral3422.padded_rows_budget
#check Spectral3422.edge_inward_padded_rows
#check Spectral3422.routed_padded_row_bound
#check Spectral3422.padded_physical_length_guard
#check Spectral3422.absorb_row_padding

/-! ## Whole-module transitive axiom audit -/

open Lean in
run_cmd do
  let owner := Name.str (.mkSimple "FareyGoldbach") "Spectral3422"
  let scope := Name.mkSimple "Spectral3422"
  let allowed := #[Name.mkSimple "propext", .str (.mkSimple "Classical") "choice",
    .str (.mkSimple "Quot") "sound"]
  let env := (← getEnv).setExporting false
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut generatedCount : Nat := 0
  let mut observed : Array Name := #[]
  for (decl, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      if env.header.moduleNames[idx.toNat]? == some owner then
        match info with
        | .axiomInfo _ => throwError m!"certificate declares an axiom: {decl}"
        | .thmInfo _ =>
          let axioms ← collectAxioms decl
          for ax in axioms do
            unless allowed.contains ax do
              throwError m!"{decl} depends on unapproved axiom {ax}; transitive axioms: {axioms}"
            unless observed.contains ax do
              observed := observed.push ax
          if (privateToUserName decl).getPrefix == scope then
            if isPrivateName decl then
              privateCount := privateCount + 1
            else
              publicCount := publicCount + 1
          else
            generatedCount := generatedCount + 1
        | _ => pure ()
  if publicCount == 0 || privateCount == 0 then
    throwError m!"incomplete certificate import: {publicCount} public and {privateCount} private theorems"
  let checked := publicCount + privateCount + generatedCount
  logInfo m!"Paper 13 checked {checked} theorem constants: {publicCount} public, \
    {privateCount} private, {generatedCount} generated."
  logInfo m!"Paper 13 transitive axiom set: {allowed.filter observed.contains}"
