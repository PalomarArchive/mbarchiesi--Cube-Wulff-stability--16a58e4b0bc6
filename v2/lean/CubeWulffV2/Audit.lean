module

public import CubeWulffV2
import CubeWulffV2.PrekopaLeindler.Induction

@[expose] public section

/-! Inspect dependencies of the substantive proved declarations.

Run with `lake env lean CubeWulffV2/Audit.lean` after `lake build`. This file is
not imported by `CubeWulffV2`. Every `#print axioms` line should report at most
`propext`, `Classical.choice` and `Quot.sound`. -/

-- The exact target propositions of Theorem 1 and Proposition 1.
#print CubeWulffV2.EntropyConstantBound
#print CubeWulffV2.entropyConstant
#print CubeWulffV2.MainLowerBound
#print CubeWulffV2.MainLowerBoundSharp
#print CubeWulffV2.SmallAsymmetry
#print CubeWulffV2.MainSharpness
#print CubeWulffV2.TheoremOne

-- Theorem 1, Proposition 1 and the passage from finite unions of boxes to general sets.
#print axioms CubeWulffV2.entropyConstantBound_twelve_twentyFifths
#print axioms CubeWulffV2.entropy_stability
#print axioms CubeWulffV2.deficit_nonneg
#print axioms CubeWulffV2.mainLowerBound
#print axioms CubeWulffV2.mainLowerBoundSharp
#print axioms CubeWulffV2.smallAsymmetry
#print axioms CubeWulffV2.mainSharpness_floor
#print axioms CubeWulffV2.mainSharpness_even
#print axioms CubeWulffV2.mainSharpness_odd
#print axioms CubeWulffV2.mainSharpness
#print axioms CubeWulffV2.theoremOne
#check CubeWulffV2.mainLowerBound
#check CubeWulffV2.mainLowerBoundSharp
#check CubeWulffV2.smallAsymmetry
#check CubeWulffV2.theoremOne

-- Equality case, scaled form (7), and the elementary asymmetry estimates (13)–(14).
#print axioms CubeWulffV2.alpha_eq_zero_iff
#print axioms CubeWulffV2.perimeter_eq_dimension_iff_ae_eq_translatedCube
#print axioms CubeWulffV2.perimeter_dilateSet
#print axioms CubeWulffV2.normalized_scaled_stability
#print axioms CubeWulffV2.alpha_lipschitz
#print axioms CubeWulffV2.alpha_le_two_mul_one_sub_inter

-- Finite unions of boxes as unions of cells of a rectangular grid; equation (15).
#print axioms CubeWulffV2.IsFiniteBoxUnion.exists_grid_realization
#print axioms CubeWulffV2.IsFiniteCubeUnion.isFiniteBoxUnion
#print axioms CubeWulffV2.RectangularGrid.directionalVariation_realize_eq_exposedArea
#print axioms CubeWulffV2.RectangularGrid.perimeter_realize_eq_facePerimeter
#print axioms CubeWulffV2.RectangularGrid.facePerimeter_eq_sum_runArea
#print axioms CubeWulffV2.RectangularGrid.sum_stepWidth_div_runLength
#print axioms CubeWulffV2.RectangularGrid.runArea_pos
#print axioms CubeWulffV2.RectangularGrid.marginal_pos

-- Lemma 1 (entropy budget) and Lemma 2 (Pinsker).
#print axioms CubeWulffV2.RectangularGrid.entropy_budget
#print axioms CubeWulffV2.sq_sub_one_le_mul_klFun
#print axioms CubeWulffV2.discretePinsker
#print axioms CubeWulffV2.RectangularGrid.excess_sq_le

-- Lemma 3 (averaging over random runs) and its geometric step.
#print axioms CubeWulffV2.RectangularGrid.sum_tupleWeight
#print axioms CubeWulffV2.RectangularGrid.sum_runWeight_ite_mem_run
#print axioms CubeWulffV2.RectangularGrid.sum_runWeight_mul_runLength
#print axioms CubeWulffV2.RectangularGrid.sum_runWeight_mul_max_sub_one
#print axioms CubeWulffV2.RectangularGrid.exp_neg_entropyS_sub_entropyT_le_sum_boxMass
#print axioms CubeWulffV2.RectangularGrid.sum_tupleWeight_mul_boxCut
#print axioms CubeWulffV2.RectangularGrid.exists_runs_overlap
#print axioms CubeWulffV2.RectangularGrid.exists_translatedCube_inter_ge

-- Proposition 2.
#print axioms CubeWulffV2.one_sub_exp_neg_sq_le
#print axioms CubeWulffV2.entropy_algebra
#print axioms CubeWulffV2.RectangularGrid.entropy_stability
#print axioms CubeWulffV2.IsFiniteBoxUnion.entropy_stability

-- Lemma 4 (strict approximation) and the components of its proof.
#check CubeWulffV2.lemmaSix
#print axioms CubeWulffV2.symmDiff_translate_coordinate_le
#print axioms CubeWulffV2.RectangularGrid.uniform_all_adjacent_fraction_sum_le
#print axioms CubeWulffV2.RectangularGrid.integral_facePerimeter_threshold
#print axioms CubeWulffV2.RectangularGrid.integral_threshold_error
#print axioms CubeWulffV2.RectangularGrid.exists_threshold_approximation
#print axioms CubeWulffV2.RectangularGrid.perimeterENN_realize_le_facePerimeter
#print axioms CubeWulffV2.perimeterENN_le_liminf
#print axioms CubeWulffV2.lemmaSix

-- Section 4: Lemma 5, Theorem 2 and its volume corollary, with the explicit coarea premise.
#print CubeWulffV2.CubeParallelCoarea
#print CubeWulffV2.CubeParallelCoareaLaw
#print CubeWulffV2.TheoremTwo
#print CubeWulffV2.TheoremTwoVolumeCorollary
#print axioms CubeWulffV2.volume_add_scaledCube_rpow_lowerBound
#print axioms CubeWulffV2.union_radius
#print axioms CubeWulffV2.parallelVolumeRadius_growth
#print axioms CubeWulffV2.monotoneOn_parallelRadiusExcess
#print axioms CubeWulffV2.parallelSet_coarea_increment
#print axioms CubeWulffV2.ae_parallelRadiusExcess_deriv_ge_of_coarea
#print axioms CubeWulffV2.alpha_div_le_asymmetryRadiusDeficit
#print axioms CubeWulffV2.parallel_asymmetry_lowerBound
#print axioms CubeWulffV2.mul_radius_div_one_add_le_of_ae_deriv
#print axioms CubeWulffV2.parallelRadiusExcess_lowerBound_of_coarea
#print axioms CubeWulffV2.theoremTwo_of_coarea
#print axioms CubeWulffV2.interpolatedVolume_of_theoremTwo
#print axioms CubeWulffV2.theoremTwoVolumeCorollary_of_theoremTwo
#print axioms CubeWulffV2.theoremTwoVolumeCorollary_of_coarea

-- Sharpness examples for Theorem 1 and Theorem 2.
#print axioms CubeWulffV2.perimeter_centeredBox_eq_sum_inv
#print axioms CubeWulffV2.deficit_bipartiteBoxPos_eq
#print axioms CubeWulffV2.bipartiteBoxDeficitPos_sub_quadratic_isBigO
#print axioms CubeWulffV2.evenBox_asymmetry_sq_div_deficit_tendsto
#print axioms CubeWulffV2.oddBox_asymmetry_sq_div_deficit_tendsto
#print axioms CubeWulffV2.volumeRadius_bmSharpnessBox
#print axioms CubeWulffV2.tendsto_bmSharpnessRatio
#print axioms CubeWulffV2.bm_quadratic_coefficient_le
#print axioms CubeWulffV2.bm_no_positive_coefficient_of_power_lt_two

-- Remarks 4 and 5.
#print axioms CubeWulffV2.scaledStabilityCoefficient_le_sharpness
#print axioms CubeWulffV2.stabilityCoefficientTransfer_of_coarea
#print axioms CubeWulffV2.deficit_ge_of_smallRadiusGap
#print axioms CubeWulffV2.boundedLipschitz_deficit_ge_of_smallRadiusGap
#print axioms CubeWulffV2.RectangularGrid.volume_cubeExpansion_realize_le
#print axioms CubeWulffV2.deficit_ge_of_uniform_smallRadiusGap
#print axioms CubeWulffV2.deficit_ge_of_theoremTwoVolumeCorollary
#print axioms CubeWulffV2.cube_parallelSet_representative_example
#print axioms CubeWulffV2.interpolationWeight_volumeRatio
#print axioms CubeWulffV2.normalizedSummandVolumeRatio
#print axioms CubeWulffV2.brunnMinkowskiNormalized_volumeRatio_of_theoremTwo
#print axioms CubeWulffV2.relativeBrunnMinkowskiDeficit_orientedCube_of_theoremTwo

-- Qualitative Brunn–Minkowski input (adapted Prékopa–Leindler).
#print axioms CubeWulffV2.PrekopaLeindler.ennreal_vec
#print axioms CubeWulffV2.volume_add_scaledCube_lowerBound

/-! ### Constant `b` of (5) and equation (6) with that constant

The declarations below live in `CubeWulffV2.EntropyConstantMax` and
`CubeWulffV2.MainConstant`, which are imported by the root module `CubeWulffV2`. -/

#print axioms CubeWulffV2.entropyConstant_isGreatest
#print axioms CubeWulffV2.entropyConstantBound_entropyConstant
#print axioms CubeWulffV2.entropyConstant_le
#print axioms CubeWulffV2.entropyConstant_le_twelve_twentyFifths
#print axioms CubeWulffV2.entropyConstant_lt_half
#print axioms CubeWulffV2.entropyConstant_gt
#print axioms CubeWulffV2.mainLowerBound_entropyConstant
#check CubeWulffV2.mainLowerBound_entropyConstant

/-! ### Appendix A: Cartesian products (Theorem 3, Lemmas 6–8, Remark 7)

The definitions are in `CubeWulffV2.Products.Defs`. Theorem 3 for `d ≥ 2` takes
`QuantitativeWulff d (fmpConstant d)` (Figalli–Maggi–Pratelli, Theorem 1.1) as a
hypothesis; this shows up in the signatures below, not in the axioms. -/

#print CubeWulffV2.divergence
#print CubeWulffV2.IsTestField
#print CubeWulffV2.IsWulffShape
#print CubeWulffV2.anisoPerimeter
#print CubeWulffV2.anisoAsymmetry
#print CubeWulffV2.blockPerimeter
#print CubeWulffV2.slicedPerimeter
#print CubeWulffV2.fitDeficit
#print CubeWulffV2.tiltConstant
#print CubeWulffV2.fmpConstant
#print CubeWulffV2.fitConstant
#print CubeWulffV2.productConstant
#print CubeWulffV2.QuantitativeWulff

-- Theorem 3 and its three steps.
#print axioms CubeWulffV2.theoremThree
#print axioms CubeWulffV2.theoremThree_one
#print axioms CubeWulffV2.products_stability
#print axioms CubeWulffV2.products_stability_one
#print axioms CubeWulffV2.products_stability_of_bounded
#print axioms CubeWulffV2.exists_bounded_unit_approx
#print axioms CubeWulffV2.products_sharpness
#print axioms CubeWulffV2.quantitativeWulff_one
#print axioms CubeWulffV2.OneDim.one_le_anisoPerimeter
#print axioms CubeWulffV2.OneDim.two_le_anisoPerimeter
#check CubeWulffV2.theoremThree
#check CubeWulffV2.theoremThree_one

-- Fubini identities (46), Lemma 6: slicing (49), decomposition (47), entropy inequalities (48).
#print axioms CubeWulffV2.setLIntegral_eq_lmarginal_mul_volume_section
#print axioms CubeWulffV2.setLIntegral_comp_eval
#print axioms CubeWulffV2.integral_blockMarginal
#print axioms CubeWulffV2.anisoPerimeter_pi_eq_sum_blockPerimeter
#print axioms CubeWulffV2.blockPerimeter_le_slicedPerimeter
#print axioms CubeWulffV2.exists_countable_norming_family
#print axioms CubeWulffV2.measurable_anisoPerimeter_blockSection
#print axioms CubeWulffV2.slicedPerimeter_le_blockPerimeter
#print axioms CubeWulffV2.ae_anisoPerimeter_blockSection_ne_top
#print axioms CubeWulffV2.Products.ae_finite_perimeter_over_complementary_base
#print axioms CubeWulffV2.integral_sectionDeficit
#print axioms CubeWulffV2.Products.summed_deficit_identity
#print axioms CubeWulffV2.entropy_first
#print axioms CubeWulffV2.entropy_chain
#print axioms CubeWulffV2.ProductEntropy.logInt_step
#print axioms CubeWulffV2.ProductEntropy.logInt_telescope

-- Lemmas 7 and 8 and the remaining pieces of Step 1.
#print axioms CubeWulffV2.fit_inequality
#print axioms CubeWulffV2.ae_sectionDeficit_nonneg
#print axioms CubeWulffV2.tilt_inequality
#print axioms CubeWulffV2.anisoAsymmetry_le_two_mul_sum_marginalOutside
#print axioms CubeWulffV2.block_estimate
#print axioms CubeWulffV2.products_algebra

-- Basic facts, scaling and the perimeter of a Wulff shape.
#print axioms CubeWulffV2.abs_anisoAsymmetry_sub_le
#print axioms CubeWulffV2.isWulffShape_pi
#print axioms CubeWulffV2.productConstant_pos
#print axioms CubeWulffV2.anisoPerimeter_smul
#print axioms CubeWulffV2.anisoPerimeter_self_le
#print axioms CubeWulffV2.ProductsSharpness.slicedPerimeter_pi

-- The cube case (sentence after the definitions, sentence after Theorem 3, Remark 7).
#print axioms CubeWulffV2.anisoPerimeter_cube
#print axioms CubeWulffV2.anisoAsymmetry_cube
#print axioms CubeWulffV2.isWulffShape_cube
#print axioms CubeWulffV2.productConstant_one_lt
#print axioms CubeWulffV2.productConstant_one_gt
