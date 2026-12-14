module

public import CubeWulff.Scalar
public import CubeWulff.Algebra
public import CubeWulff.Prism
public import CubeWulff.Asymmetry
public import CubeWulff.BoxGeometry
public import CubeWulff.Target
public import CubeWulff.Sharpness
public import CubeWulff.ScaledAsymmetry
public import CubeWulff.TranslationGeometry
public import CubeWulff.GridFibers
public import CubeWulff.RectangularGrid
public import CubeWulff.GridSlicing
public import CubeWulff.GridBoundary
public import CubeWulff.OneSidedRecovery
public import CubeWulff.GridReduction
public import CubeWulff.ThresholdCoarea
public import CubeWulff.PerimeterCalculus
public import CubeWulff.RecoveryAnalytic
public import CubeWulff.SmoothDuality
public import CubeWulff.SmoothTestApprox
public import CubeWulff.BoundedApproximation
public import CubeWulff.SignDuality
public import CubeWulff.IndicatorTranslation
public import CubeWulff.BVTranslation
public import CubeWulff.BoxPerimeter
public import CubeWulff.Anchor
public import CubeWulff.GeometricSharpness

public import CubeWulff.GridScaling
public import CubeWulff.SetScaling
public import CubeWulff.GridNormalization
public import CubeWulff.GridClassical
public import CubeWulff.MaximalSection
public import CubeWulff.GridHorizontal
public import CubeWulff.GridDeficit
public import CubeWulff.GridWulff
public import CubeWulff.PrismGeometry
public import CubeWulff.GridAveraging
public import CubeWulff.UniformGridNeighbor
public import CubeWulff.GridDistance
public import CubeWulff.GridAnchor
public import CubeWulff.PrismComparison
public import CubeWulff.GridStack
public import CubeWulff.GridGluing
public import CubeWulff.GridOneDimensional
public import CubeWulff.GridAnchorGeometry
public import CubeWulff.GridPrismStability
public import CubeWulff.GridStability
public import CubeWulff.GridThreshold
public import CubeWulff.GridFaceCoarea
public import CubeWulff.GridThresholdError
public import CubeWulff.GridRecoveryConstruction
public import CubeWulff.UniformGridBoundary
public import CubeWulff.GridThresholdSelection
public import CubeWulff.GridDensityGeometry
public import CubeWulff.GridMeshSandwich
public import CubeWulff.GridDensity
public import CubeWulff.UniformGridTail
public import CubeWulff.UniformFaceBound
public import CubeWulff.UniformBoundaryCost
public import CubeWulff.GridRecovery
public import CubeWulff.StrictApproximation
public import CubeWulff.Main
public import CubeWulff.WulffEquality
public import CubeWulff.TheoremTwo
public import CubeWulff.BoxStackDecomposition
public import CubeWulff.BoxStackFibers
public import CubeWulff.BoxStackGrid
public import CubeWulff.MeasurableSectionGluing
public import CubeWulff.BoxStackProjection
public import CubeWulff.BoxPrismStability
public import CubeWulff.BoxUnionGridStability
public import CubeWulff.UnionRadius
public import CubeWulff.ParallelRadius
public import CubeWulff.ParallelRadiusDerivative
public import CubeWulff.TheoremTwoConclusion
public import CubeWulff.BoxSharpnessLimits
public import CubeWulff.TheoremTwoSharpness
public import CubeWulff.InductionConstant
public import CubeWulff.SmallRadiusApproximation
public import CubeWulff.ParallelRepresentativeExample
public import CubeWulff.OrientedCubeBrunnMinkowski
/-!
Formalisation of the two main estimates in
"Quantitative stability of the cube Wulff inequality with optimal dimensional
dependence". Theorem 1 gives the perimeter coefficient 1/(72 n). Theorem 2
uses the cube specialization of the parallel-set coarea inequality.

`CubeWulff.mainLowerBound` proves the general-set lower bound.
`CubeWulff.theoremOne` combines it with the sharpness assertion.
`CubeWulff.RectangularGrid.face_deficit_prism_decomposition` and
`CubeWulff.RectangularGrid.directed_variation_identity` give the two identities
of Lemma 1 on a rectangular grid. `CubeWulff.boxStack_deficit_decomposition`
and `CubeWulff.boxStack_directed_variation_identity` give them for prescribed
stacks of finite box unions, with distributional perimeter.
`CubeWulff.boxStack_gluing` proves all three bounds of Lemma 4.
`CubeWulff.measurableSection_gluing` extends them to measurable sections of
finite measure, using the section-jump formula (13).
`CubeWulff.union_radius` proves Lemma 7 for the chosen Lebesgue representative.
`CubeWulff.lemmaSix` proves strict approximation by finite unions of cubes,
preserving unit volume at every index when the target has unit volume.
`CubeWulff.theoremTwo_of_coarea` proves the current volume-radius bound for every
interpolation parameter in (0, 1) from the cube case of Barchiesi–Julin's Lemma 3.
`CubeWulff.theoremTwoVolumeCorollary_of_coarea` gives the resulting parallel-volume
estimate at every positive radius.
`CubeWulff.tendsto_bmSharpnessRatio` gives the limiting coefficient
`1/(2n²)` for even-dimensional boxes at every fixed interpolation parameter.
`CubeWulff.stabilityCoefficientTransfer_of_coarea` transfers an arbitrary
coefficient of normalized stability to concentration.
`CubeWulff.deficit_ge_of_uniform_smallRadiusGap` recovers the perimeter bound
by strict approximation.
The perimeter is defined concretely by directional distributional variation.
See `README.md` for the mathematical conventions and verification instructions.
-/
