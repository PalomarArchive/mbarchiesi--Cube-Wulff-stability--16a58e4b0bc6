# Cube Wulff stability: Lean formalisation

> This package formalizes the **first version** of the paper (23 November
> 2026), with the constant `1/(72 n)`; "the manuscript" below means that
> version. The second version is formalized in [`../../v2/lean`](../../v2/lean).

The **1/(72 n) lower bound is proved for arbitrary unit-volume sets of
finite anisotropic perimeter**, using the concrete distributional definition
below. The entry point is `CubeWulff/Main.lean`:

```lean
theorem mainLowerBound : MainLowerBound
theorem theoremOne : TheoremOne
```

These are unconditional declarations. The proof establishes finite-grid
stability and constructs recovery sequences. The three `sorry` placeholders
belong to the standalone statement in `Challenge.lean`. The axiom audit
of the solution reports only `propext`, `Classical.choice`, and `Quot.sound`.
The proof of Theorem 2 and its all-radius volume corollary takes the cube
case of Barchiesi–Julin's Lemma 3 as its sole external geometric premise.

## Exact statement and conventions

For every integer `n ≥ 2` and every null-measurable set `E : Set (Fin n → ℝ)`
with Lebesgue volume one and finite anisotropic perimeter:

```text
(1 / (72 * n)) * alpha n E ^ 2 ≤ perimeter E - n.
```

The cube is `(-1/2,1/2)^n`. The asymmetry `alpha` is the infimum of actual
symmetric-difference volumes over all translations of this cube.

`directionalVariation E i` is the extended-real supremum of
`|∫_E Dφ(x)[e_i] dx|` over compactly supported C¹ real functions with `|φ| ≤ 1`.
Throughout the formalization, `perimeterENN E` is defined as half the sum
of these variations, as in (2). `HasFinitePerimeter E` requires null
measurability and finiteness of this sum before passing to the real-valued
`perimeter E`. The classical identifications with the reduced-boundary
integral and the usual finite-perimeter condition serve as background.

`theoremOne` combines the **1/(72 n)** lower bound with the dimensional
sharpness ceiling `n / (8 ⌊n²/4⌋)` in all dimensions `n ≥ 2` (specializing to
`1/(2 n)` for even `n` and `n / (2(n² - 1))` for odd `n`), established by
actual centered bipartite boxes.

The source is [`../Cube_Wulff_stability.tex`](../Cube_Wulff_stability.tex),
the TeX source of the file `Cube_Wulff_stability` at
[cvgmt.sns.it/paper/8281](https://cvgmt.sns.it/paper/8281/).
[formalization.yaml](formalization.yaml) maps its numbered results to the Lean
declarations and records the scope of each proof.

## Manuscript coverage

The map covers both theorems, all seven lemmas, Proposition 1 and all three
numbered remarks. It also covers the volume corollary (7) and both sharpness
examples. Coverage of these results is complete with the perimeter definition
above and two accepted geometric inputs. Theorem 2 uses the cube case of
Barchiesi–Julin's Lemma 3. The pointwise converse in Remark 2 uses the
classical outer Minkowski-content identity for bounded Lipschitz open sets.
The manifest marks a declaration as `conditional` when its Lean signature
takes one of these inputs or a preceding result as a hypothesis.

The equality case in the introduction follows from Theorem 1 and
`alpha_eq_zero_iff`. If the asymmetry is zero, the centers of any sequence
of translated cubes approaching the set in symmetric-difference volume
are Cauchy. Their limit gives a translate equal to the set almost everywhere.
For unit-volume sets of finite perimeter in dimension `n ≥ 2`,
`perimeter_eq_dimension_iff_ae_eq_translatedCube` characterizes `Pₙ(E) = n`.

The extension following Lemma 4 is proved by `measurableSection_gluing`.
Each layer can have any Lebesgue measurable section of finite measure,
including a null section. Equation (13) defines the vertical contribution
by the end faces and the jumps between consecutive sections.

### Equation-by-equation coverage

The numbers below refer to the current manuscript. A proof can establish a
numbered result while using different intermediate estimates. The table
identifies where that happens and which statements take an external premise.

| Equations | Coverage in Lean |
|---|---|
| (1) | The inequality for a general convex Wulff shape is a cited result. The project proves its cube specialization in (5). The other shapes and conjectures in the introduction serve as background. |
| (2)–(3) | `perimeterENN` uses (2) as the definition of perimeter and `alpha` gives the infimum over translations in (3). The introduction recalls the classical reduced-boundary representation and the cube support function as background for (2). |
| (4)–(5) | `theoremOne` and `normalized_scaled_stability` give the unit-volume and scaled estimates. The equality classification and both box sharpness limits have their own proofs. Translation invariance of asymmetry is public. Translation invariance of each directional variation is proved inside `WulffEquality`; summing it gives invariance of the perimeter and deficit. |
| (6)–(7) | Theorem 2 takes the cube case of Barchiesi–Julin's Lemma 3. The implication from (6) to (7) is proved directly. The even-dimensional sharpness example for (6) is independent of coarea. |
| (8)–(19) | The deficit, the asymmetry Lipschitz bound, the stack and prism definitions, the perimeter splitting, the fiber integral, the projection bound and both identities of Lemma 1 are covered. Box stacks are represented up to null sets. The fiber-integral theorem (14) is stated for box-union sections. For the extension after Lemma 4 the vertical term is defined directly by (13). |
| (20)–(28) | The scalar bounds, classical Wulff and maximal-section estimates, and all three gluing bounds are proved with the manuscript's constants. The scalar proof uses inequalities for logarithms and exponentials. |
| (29)–(34) | Layer sums give the mismatch, exceptional-fiber estimates, mass profile and hull bounds. For (32), `GridAnchorGeometry` constructs a prism of the required volume and `GridAnchor` controls its distance from the stack in the small-mismatch case. The Lean construction keeps the left endpoint when resizing the interval. In the large-mismatch case the proof bounds asymmetry directly. The existential estimate with constant `16 V / M` for the distance from the stack to this prism has no separate theorem. |
| (35)–(42) | The prism induction, the one-dimensional base case, Proposition 1 and strict approximation with exact unit volumes are proved. The proof of Theorem 1 itself uses a one-sided recovery sequence, which suffices for the lower bound. |
| (43)–(45) | The BV translation bound is proved. Lean averages and thresholds on finite grids, proves exact finite-grid coarea, and controls the mass outside the inner box. The whole-space averaging operator and the displayed global identities in this proof of (42) have no literal counterparts in the project. |
| (46)–(49) | (46) is unconditional. (47) and both inequalities in (48) follow from cube coarea, with finite perimeter almost everywhere as stated. The perimeter bound at each interior differentiability point is also proved. The manuscript's perturbation and Jacobian expansion are an alternative proof absent from Lean. For (49), `alpha_div_le_asymmetryRadiusDeficit` proves the endpoint inequality and its proof contains the intervening scalar steps. |

Remark 1 and the two numerical orders of sharpness are unconditional.
Remark 2's converse for a **single** bounded Lipschitz open set follows
from the accepted closed-cube outer Minkowski-content identity. The
grid-uniform converse is proved independently by approximation. Remark 3
follows from (6) by normalization and homogeneity for open cubes of any orientation. The
specific numerical drawings in Figures 1 and 2 have no separate Lean examples.

## Finite unions of boxes, Lemmas 1–5 and Proposition 1

`IsFiniteBoxUnion.exists_boxStack` represents a finite union of open boxes
as a stack up to a null set. Given a stack with prescribed sections,
`exists_boxStack_grid_realization` keeps its vertical cuts and represents
every section on the same base grid. Both results allow empty layers.
`RectangularGrid.directionalVariation_realize_eq_exposedArea` identifies each
directional variation with the area of the exposed faces perpendicular to that
direction. Summing the variations and dividing by two gives the distributional
perimeter of the union. For a prescribed stack, the vertical term is half
the sum of the jumps between sections, including the two end faces (13).
It also equals the integral of the number of runs in each vertical fiber (14)
and bounds the measure of the projection (15).

| Manuscript result | Lean declaration in the `CubeWulff` namespace |
|---|---|
| Lemma 1. Perimeter split (12), deficit decomposition (18) and directed interface identity (19) for the prescribed stack | `boxStack_perimeter_eq_slices_add_vertical`, `boxStack_deficit_decomposition`, `boxStack_directed_variation_identity`. The grid version in `GridStack` is available as `RectangularGrid.directed_variation_identity` and `RectangularGrid.directed_variational_identity`. |
| Lemma 2. Scalar estimates (21)–(23) | `g_ge_log_deficit`, `beta_sq_le_g`, `g_outside` and the bounds on the constants in `Scalar`. |
| Lemma 3. Classical Wulff inequality and the bound from the maximal section | `IsFiniteBoxUnion.wulff`, `boxStack_deficit_ge_maximal_section`. |
| Lemma 4. Gluing for a stack of box unions of volume one in total | `boxStack_gluing` gives the bounds with `18 V / M` and `72 V / M` for every maximum section measure `M > 0`. If `M ≥ 1/2`, it also gives the bound with `144 V`. |
| Lemma 5. Stability of a unit-volume prism over a finite union of boxes | `IsFiniteBoxUnion.prism_stability` takes the induction hypothesis in the base dimension. `IsFiniteBoxUnion.prism_stability_one` handles the one-dimensional base. |
| Proposition 1. Stability for a finite union of boxes of unit volume | `IsFiniteBoxUnion.unit_stability` gives `α² ≤ 72 n (P − n)` with the distributional perimeter. |

For the measurable-section extension, the Lean proof approximates each
section in symmetric-difference volume by finite box unions of exactly the
same volume. This preserves the weights, the maximal section mass and the
volume-one condition at every index. The prism asymmetries and the jump
term converge, so all three bounds pass to the limit, including (28) at
`M = 1/2`. The sections need no perimeter bound.

## Lemma 6

`CubeWulff.lemmaSix` in `CubeWulff/StrictApproximation.lean` proves that every
set of finite volume and finite anisotropic perimeter in dimension `n ≥ 1`
admits a sequence of finite unions of open axis-parallel cubes. The volumes
of the symmetric differences tend to zero, and the distributional perimeters
converge to the perimeter of the target. If the target has volume one, every
member of the sequence has volume exactly one.

The grid perimeter bound gives the upper limit. Lower semicontinuity gives
the matching lower limit. For unit volume, a dilation of each approximant
fixes its volume, and the dilation factors tend to one.

## Lemma 7 and growth of the parallel-volume radius

`CubeWulff.union_radius` proves (46) for the chosen Lebesgue-measurable
representative of a unit-volume set. For every `ρ > 0` with finite expansion
volume, put `F = E + ρQ` and `a = |F|^(1/n)`. Then

```text
ρ + (1 + α(E)/2)^(1/n) ≤ a (1 + α(a⁻¹F)/2)^(1/n).
```

`CubeWulff.volume_add_scaledCube_rpow_lowerBound` gives the qualitative
Brunn–Minkowski estimate for a summand of arbitrary positive finite volume.
With `E₀ = E` and `Eᵤ = E + uQ` for `u > 0`,
`CubeWulff.parallelVolumeRadius_growth` gives `aᵥ ≥ aᵤ + v − u`.
For a unit-volume set, `CubeWulff.monotoneOn_parallelRadiusExcess` gives
monotonicity of `hᵤ = aᵤ − 1 − u` on `[0,r]` whenever `|Eᵣ|` is finite.
Here `h₀ = 0`, and the proof also covers a jump at zero.

## Theorem 2

`CubeWulff.TheoremTwo : Prop` states equation (6) for every dimension
`n ≥ 2`, every Lebesgue-measurable representative `E` of volume one and
every real `0 < t < 1`. The right side below uses extended volume, including
infinite volume.

```text
1 + t(1−t) αₙ(E)² / (1152 n²) ≤ |(1−t)E + tQₙ|^(1/n).
```

`CubeWulff.theoremTwo_of_coarea` proves (6) assuming `CubeParallelCoareaLaw n`
in each dimension `n ≥ 2`. This is the cube case of Lemma 3 of Barchiesi and
Julin with the project's distributional perimeter. The hypothesis applies
to every Lebesgue-measurable set of finite volume in dimension `n`.
`parallelSet_coarea_increment` applies it to `Eᵤ` and gives
`|Eᵤ| + ∫ᵤᵛ P(Eₛ) ds ≤ |Eᵥ|` for `0 ≤ u < v` with finite terminal volume.
At every interior differentiability point of the radius, lower semicontinuity
of perimeter then gives `P(Eᵤ) ≤ n aᵤ^(n−1) a′ᵤ` and finite perimeter.
`ae_parallelRadiusExcess_deriv_ge_of_coarea` combines this with (5) to give
`h′ᵤ ≥ α(aᵤ⁻¹ Eᵤ)² / (72 n²)` almost everywhere on `(0,r)`.
The manuscript proves this differential estimate by a perturbation of the
identity and a Jacobian expansion. The Lean proof uses the stated coarea input.
[Barchiesi and Julin, Lemma 3, p. 8](https://arxiv.org/pdf/1608.07990#page=8)

If the excess at radius `r` is small, Lemma 7 gives
`α(aᵤ⁻¹ Eᵤ) ≥ α(E)/(4(1+u))` for `0 < u ≤ r`. Integrating (48) then gives
`hᵣ ≥ α(E)² r / (1152 n² (1+r))`. Monotonicity allows a right jump at zero.
For larger excess the same bound follows directly. Taking `r = t/(1−t)`
gives (6), including the case of infinite expansion volume.

`CubeWulff.theoremTwoVolumeCorollary_of_theoremTwo` deduces (7) from (6).
The coarea-based proof is `CubeWulff.theoremTwoVolumeCorollary_of_coarea`.
For every `r > 0` it gives the extended-volume inequality

```text
(1+r)^n + r (1+r)^(n−2) αₙ(E)² / (1152 n) ≤ |E + rQₙ|.
```

## Sharpness and final remarks

For Theorem 1, `evenBox_asymmetry_sq_div_deficit_tendsto` and
`oddBox_asymmetry_sq_div_deficit_tendsto` give the limits of `α²/(P−n)`
along the individual box families in the paper. The limits are `2n` in
even dimension and `2(n²−1)/n` in odd dimension.
For the even family the exact deficit `n (cosh ε − 1)` follows from
`perimeter_centeredBox_eq_sum_inv`, `bipartiteLengths_prod`,
`bipartiteLengths_sum_inv` and `Real.cosh_eq`.
`induction_constant_constraints_iff` verifies all four numerical constraints
of Remark 1 and shows that the gluing constraint at `n = 2` forces `C ≥ 72`
in this induction.

For Theorem 2, fix `0 < t < 1` and even `n ≥ 2`. The volume radius of the
interpolated box is `√(1 + 2t(1−t)(cosh ε − 1))`.
`tendsto_bmSharpnessRatio` gives the limit of its excess divided by
`t(1−t)α²` as `1/(2n²)`. Hence every admissible coefficient at this
fixed `t` is at most `1/(2n²)`. Replacing the square by a real power
`p < 2` rules out every positive coefficient. These box computations are
unconditional.

**Remark 2.** `stabilityCoefficientTransfer_of_coarea` transfers every
admissible coefficient `κ` in (5) to `κ/16` in (6), assuming cube coarea.
The converse has two forms.

- For one bounded open set `E`, `deficit_ge_of_smallRadiusGap` takes the
  closed-cube outer Minkowski-content identity for that set.
  `boundedLipschitz_deficit_ge_of_smallRadiusGap` takes the classical
  identity for bounded Lipschitz open sets in the given dimension as a hypothesis.
  For an open summand, passing from the closed cube to the open cube
  gives exactly the same expansion. [Chambolle, Lisini and Lussardi, Theorem 3.4 and Remark 3.6](https://arxiv.org/pdf/1203.5190#page=7)
- Given the same small-radius coefficient on all unit-volume grid unions,
  `deficit_ge_of_uniform_smallRadiusGap` proves `P(E)−n ≥ c α(E)²` for
  every unit-volume set of finite perimeter. The proof bounds the expansion
  of grid cells and uses strict approximation. In particular, (7) yields
  the perimeter coefficient `1/(1152 n)` by this route. Invoking the
  coarea-based proof of (7) uses Barchiesi–Julin's Lemma 3. The example
  `cube_parallelSet_representative_example` proves that adding a countable
  dense null set to a cube makes every positive expansion fill the whole space.

**Remark 3.** From (6), `brunnMinkowskiNormalized_volumeRatio_of_theoremTwo`
gives the normalized deficit bound with weight `s/(1+s)²`, where
`s = (|K|/|L|)^(1/n)`. The homogeneous bound for any open cube of positive side,
including translations and rotations, uses the relative asymmetry with
respect to that cube. Its denominator is
`4608 n² max(σ,1/σ)^(1/n)`, where `σ = |K|/|L|`.
See `relativeBrunnMinkowskiDeficit_orientedCube_of_theoremTwo`.

## Qualitative Brunn–Minkowski bound

The qualitative volume bound uses the proof of
Prékopa–Leindler in [`CubeWulff/PrekopaLeindler`](CubeWulff/PrekopaLeindler).
The six modules adapt the Apache-2.0 formalization by Scott Armstrong,
Tuomo Kuusi and Amélie Loher to the project's namespace and coordinate space.
`CubeBrunnMinkowski.lean` also adapts their positive-volume argument to sums
with an open cube. Mathlib is the library's only direct package dependency.
[Original Prékopa–Leindler proof](https://github.com/scottnarmstrong/EllipticRegularityLean/tree/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/FunctionalInequalities/PrekopaLeindler)
and [Brunn–Minkowski argument](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/FunctionalInequalities/BrunnMinkowski/Core.lean).

## Proof structure

| Stage | Principal modules and result |
|---|---|
| Scalar estimates | `Scalar`, `Algebra`, `Prism`: aspect-ratio estimates, coefficient-one gluing algebra, and the constant 72 dimensional margin. |
| Actual finite grids | `RectangularGrid`, `GridSlicing`, `GridBoundary`, `GridHorizontal`, `GridDeficit`: cell volumes, exposed-face perimeter, Boolean fibers, exact horizontal/vertical slicing, and maximal sections. |
| Classical inequality and base case | `GridWulff`, `GridOneDimensional`: classical grid Wulff inequality; one-component interval identification; `alpha_1² ≤ 4 (P_1−1)`. |
| Prism and anchor geometry | `PrismGeometry`, `PrismComparison`, `GridPrismStability`, `GridDistance`, `GridAnchorGeometry`, `GridStack`, `GridGluing`: actual product volumes, normalized-base comparison, consecutive-layer anchor, exact resizing cost, and weighted section-prism comparison. |
| Complete finite-grid theorem | `GridStability`, `GridScaling`, `SetScaling`, `GridNormalization`: `unit_grid_stability` and arbitrary-volume `finite_grid_stability`. |
| Analytic translation estimate | `PerimeterCalculus`, `RecoveryAnalytic`, `SmoothDuality`, `SmoothTestApprox`, `BoundedApproximation`, `SignDuality`, `IndicatorTranslation`, `BVTranslation`: `|E △ (E+h e_i)| ≤ h TV_i(E)`. |
| Grid averaging and coarea | `GridAveraging`, `UniformGridNeighbor`, `GridThreshold`, `GridFaceCoarea`, `GridThresholdError`: contraction, exact threshold coarea, and averaged approximation error. |
| Exterior faces and density | `UniformFaceBound`, `UniformBoundaryCost`, `UniformGridBoundary`, `UniformGridTail`, `GridDensityGeometry`, `GridMeshSandwich`, `GridDensity`: sharp interior variation coefficient, explicit boundary-tail costs, and uniform-grid density. |
| Recovery, sharpness, and conclusion | `GridThresholdSelection`, `GridRecoveryConstruction`, `GridRecovery`, `OneSidedRecovery`, `BoxGeometry`, `BoxPerimeter`, `Sharpness`, `GeometricSharpness`, `Main`: actual positive-volume approximants, volume-matched radii, one-sided perimeter recovery, bipartite box sharpness in all dimensions, and the unconditional main theorem. |

The recovery proof does not require equality between the distributional and
exposed-face perimeters of approximants. Exact coarea gives

```text
∫₀¹ facePerimeter(threshold E t) dt
  ≤ perimeter E + (n/h) * volume(E \ innerBox).
```

Density and arbitrarily large boxes make both the threshold error and boundary
term small. A single threshold controls perimeter and error simultaneously.
The resulting sets have positive volume; their volume radii converge to one,
and the previously proved finite-grid inequality passes to the limit.

## Reproducibility

```sh
lake exe cache get
lake build
lake env lean CubeWulff/Audit.lean
ruby scripts/check-manuscript-coverage.rb
```

The coverage check reads the TeX source of the paper,
`../Cube_Wulff_stability.tex`, in the folder above this package. The check
matches the numbered results to the manuscript entries in the
manifest, checks each Lean name through its listed module and through
`import CubeWulff`, and rejects any transitive axiom outside `propext`,
`Classical.choice` and `Quot.sound`.

For a local HTML index after changing public imports, run the following from
`docbuild/`. Cleaning that package clears the previous index entries that
doc-gen4 would otherwise reuse.

```sh
lake clean docbuild
DOCGEN_SRC=file DISABLE_EQUATIONS=1 lake build CubeWulff:docs
```

## Palomar Registry

This repository is structured for submission to the [Palomar Registry](https://submit.palomar-registry.org/):

- `Challenge.lean`: standalone statement of Theorem 1 (`mainLowerBound`, `mainSharpness`, `theoremOne`) importing only `Mathlib`.
- `Solution.lean`: proves the Challenge declarations using `CubeWulff`.
- `comparator.json`: Comparator configuration verifying `Solution` against `Challenge` using only `[propext, Quot.sound, Classical.choice]`.
- `formalization.yaml`: project metadata in `formalization.yaml` v0.4 format.

