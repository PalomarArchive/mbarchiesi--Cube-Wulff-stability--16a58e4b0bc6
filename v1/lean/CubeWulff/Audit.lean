module

public import CubeWulff
import CubeWulff.PrekopaLeindler.Induction

@[expose] public section

/-! Inspect dependencies of the substantive proved declarations. -/

#print axioms CubeWulff.g_ge_log_deficit
#print axioms CubeWulff.g_nonneg
#print axioms CubeWulff.g_outside
#print axioms CubeWulff.log_deficit_lower_left
#print axioms CubeWulff.log_deficit_lower_right
#print axioms CubeWulff.beta_sq_le_g
#print axioms CubeWulff.margin_lower
#print axioms CubeWulff.margin_numeric
#print axioms CubeWulff.c₀_lower
#print axioms CubeWulff.deficit_decomposition
#print axioms CubeWulff.gluing_from_anchor_of_pos
#print axioms CubeWulff.stack_transfer
#print axioms CubeWulff.prism_numerical_bound
#print axioms CubeWulff.volume_translatedCube
#print axioms CubeWulff.alpha_lipschitz
#print axioms CubeWulff.volume_centeredBox
#print axioms CubeWulff.overlap_le_prod_min
#print axioms CubeWulff.overlap_center_eq_prod_min
#print axioms CubeWulff.bipartite_box_coefficient_le
#print axioms CubeWulff.beta_sq_le_log_deficit
#print axioms CubeWulff.cubeMismatch_lipschitz
#print axioms CubeWulff.alpha_translateSet
#print axioms CubeWulff.RectangularGrid.cells_disjoint
#print axioms CubeWulff.RectangularGrid.volume_realize
#print axioms CubeWulff.RectangularGrid.symmetricDifference_eq_sum
#print axioms CubeWulff.GridFibers.jumps_eq_twice_runs
#print axioms CubeWulff.GridFibers.single_run_convex
#print axioms CubeWulff.GridFibers.high_endpoints_hull
#print axioms CubeWulff.GridFibers.anchor_exceptional_controls
#print axioms CubeWulff.GridFibers.sectionDistance_le_sigma
#print axioms CubeWulff.RectangularGrid.volume_realize_slices
#print axioms CubeWulff.RectangularGrid.face_deficit_prism_decomposition
#print axioms CubeWulff.RectangularGrid.directed_variation_identity
#print axioms CubeWulff.RectangularGrid.directed_variational_identity
#print axioms CubeWulff.RectangularGrid.normalized_eta_identity
#print axioms CubeWulff.RectangularGrid.next_join_last_iff
#print axioms CubeWulff.GridBoundary.faceCount_eq_twice_runs
#print axioms CubeWulff.GridBoundary.verticalFaceSum_eq_twice_verticalPerimeter
#print axioms CubeWulff.Anchor.weighted_mismatch_with_resizing
#print axioms CubeWulff.exists_threshold_recovery_bounds
#print axioms CubeWulff.lowerBound_of_oneSidedRecovery
#print axioms CubeWulff.mainLowerBound_of_gridStability_and_recovery
#print axioms CubeWulff.directionalVariation_congr_ae
#print axioms CubeWulff.perimeterTest_translation_integral_bound
#print axioms CubeWulff.exists_smooth_compact_uniform_approx
#print axioms CubeWulff.exists_perimeterTest_uniform_approx
#print axioms CubeWulff.exists_bounded_compact_L1_approx
#print axioms CubeWulff.sign_norm_le_of_smooth_test_bound
#print axioms CubeWulff.abs_integral_charDiff_translate_mul_test
#print axioms CubeWulff.symmDiff_translate_coordinate_le
#print axioms CubeWulff.alpha_centeredBox
#print axioms CubeWulff.perimeterENN_centeredBox_le_faceSum
#print axioms CubeWulff.hasFinitePerimeter_centeredBox
#print axioms CubeWulff.mainSharpness_floor
#print axioms CubeWulff.mainSharpness_even
#print axioms CubeWulff.mainSharpness_odd
#print axioms CubeWulff.mainSharpness

-- Prints the exact target propositions, proved by the declarations below.
#print CubeWulff.TheoremOne
#print CubeWulff.FiniteGridStability

-- Actual finite-grid lower bound, normalization, and analytic recovery components.
#print axioms CubeWulff.RectangularGrid.face_wulff
#print axioms CubeWulff.RectangularGrid.alpha_sq_le_four_face_deficit_one
#print axioms CubeWulff.RectangularGrid.alpha_le_anchorPrism_add
#print axioms CubeWulff.RectangularGrid.grid_prism_stability
#print axioms CubeWulff.RectangularGrid.alpha_anchorPrism_le_average
#print axioms CubeWulff.unit_grid_stability
#print axioms CubeWulff.finite_grid_stability
#print axioms CubeWulff.RectangularGrid.uniform_all_adjacent_fraction_sum_le
#print axioms CubeWulff.RectangularGrid.integral_facePerimeter_threshold
#print axioms CubeWulff.RectangularGrid.integral_threshold_error_le_twice_gridDistance
#print axioms CubeWulff.RectangularGrid.uniform_boundary_occupiedMass_le
#print axioms CubeWulff.RectangularGrid.exists_threshold_approximation
#print axioms CubeWulff.gridRecovery_of_approximations

#print axioms CubeWulff.RectangularGrid.uniform_grid_density
#print axioms CubeWulff.RectangularGrid.uniform_integral_facePerimeter_le_perimeter_add_tail
#print axioms CubeWulff.exists_grid_approximation
#print axioms CubeWulff.gridRecovery
#print axioms CubeWulff.mainLowerBound
#print axioms CubeWulff.theoremOne
#print axioms CubeWulff.alpha_eq_zero_iff
#print axioms CubeWulff.perimeter_eq_dimension_iff_ae_eq_translatedCube
#check CubeWulff.mainLowerBound
#check CubeWulff.theoremOne
#print CubeWulff.MainLowerBound

-- The geometric statements for the article's finite unions of open boxes.
#print axioms CubeWulff.IsFiniteBoxUnion.exists_grid_realization
#print axioms CubeWulff.IsFiniteBoxUnion.exists_boxStack
#print axioms CubeWulff.exists_boxStack_grid_realization
#print axioms CubeWulff.RectangularGrid.directionalVariation_realize_eq_exposedArea
#print axioms CubeWulff.RectangularGrid.perimeter_realize_eq_facePerimeter
#print axioms CubeWulff.boxStack_perimeter_eq_slices_add_vertical
#print axioms CubeWulff.boxStack_vertical_variation_eq_section_symmDiff
#print axioms CubeWulff.boxStack_vertical_perimeter_eq_integral_runs
#print axioms CubeWulff.boxStack_projection_bounds
#print axioms CubeWulff.boxStack_deficit_decomposition
#print axioms CubeWulff.boxStack_directed_variation_identity
#print axioms CubeWulff.IsFiniteBoxUnion.wulff
#print axioms CubeWulff.boxStack_deficit_ge_maximal_section
#print axioms CubeWulff.boxStack_gluing
#print axioms CubeWulff.exists_isFiniteBoxUnion_approximation
#print axioms CubeWulff.tendsto_sectionJumpMismatch
#print axioms CubeWulff.measurableSection_gluing
#print axioms CubeWulff.IsFiniteBoxUnion.prism_stability
#print axioms CubeWulff.IsFiniteBoxUnion.prism_stability_one
#print axioms CubeWulff.IsFiniteBoxUnion.unit_stability

#check CubeWulff.lemmaSix
#print axioms CubeWulff.RectangularGrid.perimeterENN_realize_le_facePerimeter
#print axioms CubeWulff.perimeterENN_le_liminf
#print axioms CubeWulff.lemmaSix

-- The current Theorem 2 and its volume corollary, with their explicit coarea premise.
#print CubeWulff.TheoremTwo
#print CubeWulff.TheoremTwoVolumeCorollary
#print axioms CubeWulff.perimeter_dilateSet
#print axioms CubeWulff.normalized_scaled_stability
#print axioms CubeWulff.PrekopaLeindler.ennreal_vec
#print axioms CubeWulff.volume_add_scaledCube_lowerBound
#print axioms CubeWulff.volume_add_scaledCube_rpow_lowerBound
#print axioms CubeWulff.union_radius
#print axioms CubeWulff.parallelVolumeRadius_growth
#print axioms CubeWulff.parallelRadiusExcess_zero
#print axioms CubeWulff.monotoneOn_parallelRadiusExcess
#print axioms CubeWulff.parallelSet_coarea_increment
#print axioms CubeWulff.parallelPerimeter_le_radius_deriv_of_coarea
#print axioms CubeWulff.ae_parallelRadiusExcess_deriv_ge_of_coarea
#print axioms CubeWulff.parallel_asymmetry_lowerBound
#print axioms CubeWulff.mul_radius_div_one_add_le_of_ae_deriv
#print axioms CubeWulff.parallelRadiusExcess_lowerBound_of_coarea
#print axioms CubeWulff.theoremTwo_of_coarea
#print axioms CubeWulff.interpolatedVolume_of_theoremTwo
#print axioms CubeWulff.theoremTwoVolumeCorollary_of_theoremTwo
#print axioms CubeWulff.theoremTwoVolumeCorollary_of_coarea

-- Optimal dimensional orders and the final remarks of the current manuscript.
#print axioms CubeWulff.perimeter_centeredBox_eq_sum_inv
#print axioms CubeWulff.deficit_bipartiteBoxPos_eq
#print axioms CubeWulff.evenBox_asymmetry_sq_div_deficit_tendsto
#print axioms CubeWulff.oddBox_asymmetry_sq_div_deficit_tendsto
#print axioms CubeWulff.bipartiteBoxDeficitPos_sub_quadratic_isBigO
#print axioms CubeWulff.induction_constant_constraints_iff
#print axioms CubeWulff.volumeRadius_bmSharpnessBox
#print axioms CubeWulff.tendsto_bmSharpnessRatio
#print axioms CubeWulff.bm_quadratic_coefficient_le
#print axioms CubeWulff.bm_no_positive_coefficient_of_power_lt_two
#print axioms CubeWulff.scaledStabilityCoefficient_le_sharpness
#print axioms CubeWulff.stabilityCoefficientTransfer_of_coarea
#print axioms CubeWulff.deficit_ge_of_smallRadiusGap
#print axioms CubeWulff.boundedLipschitz_deficit_ge_of_smallRadiusGap
#print axioms CubeWulff.RectangularGrid.volume_cubeExpansion_realize_le
#print axioms CubeWulff.deficit_ge_of_uniform_smallRadiusGap
#print axioms CubeWulff.deficit_ge_of_theoremTwoVolumeCorollary
#print axioms CubeWulff.cube_parallelSet_representative_example
#print axioms CubeWulff.interpolationWeight_volumeRatio
#print axioms CubeWulff.normalizedSummandVolumeRatio
#print axioms CubeWulff.brunnMinkowskiNormalized_volumeRatio_of_theoremTwo
#print axioms CubeWulff.relativeBrunnMinkowskiDeficit_orientedCube_of_theoremTwo
