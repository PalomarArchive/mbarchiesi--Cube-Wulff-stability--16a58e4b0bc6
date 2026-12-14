# Cube Wulff stability (second version): Lean formalisation

This package formalizes the second version of *Quantitative Stability of the
Cube Wulff Inequality with Optimal Dimensional Dependence*,
the file `Cube_Wulff_stability_v2` at
[cvgmt.sns.it/paper/8281](https://cvgmt.sns.it/paper/8281/), whose TeX source
is [`../Cube_Wulff_stability_v2.tex`](../Cube_Wulff_stability_v2.tex). Equation,
lemma and remark numbers below refer to that file.

The **1/(4 n) lower bound, its sharper form (6) and Proposition 1 are proved
for arbitrary unit-volume sets of finite anisotropic perimeter**, with the
concrete distributional perimeter described below. The entry point is
`CubeWulffV2/Main.lean`:

```lean
theorem mainLowerBound : MainLowerBound
theorem mainLowerBoundSharp : MainLowerBoundSharp
theorem smallAsymmetry : SmallAsymmetry
theorem theoremOne : TheoremOne
```

These declarations are unconditional. The five `sorry` placeholders in the
repository belong to the standalone statement in `Challenge.lean`. The
transitive axioms of the audited library declarations are among `propext`,
`Classical.choice` and `Quot.sound`.
Theorem 2 and its parallel-volume corollary take the cube case of
Barchiesi–Julin's Lemma 3 as their external geometric premise.
Theorem 3 of the appendix on Cartesian products is proved for a
distributional anisotropic perimeter (`CubeWulffV2.theoremThree`). For
factors of dimension `d ≥ 2` it takes the quantitative Wulff inequality of
Figalli, Maggi and Pratelli in dimension `d` as a hypothesis; for `d = 1` it
is unconditional. See [Appendix A](#appendix-a-cartesian-products-theorem-3).

## Exact statement and conventions

The cube is `Qₙ = (-1/2,1/2)^n`. The asymmetry `alpha n E` is the infimum
of the symmetric-difference volumes `|E △ (z + Qₙ)|` over all `z`, as in (3).

`directionalVariation E i` is the extended-real supremum of
`|∫_E Dφ(x)[e_i] dx|` over compactly supported C¹ real functions with
`|φ| ≤ 1`. The perimeter `perimeterENN E` is half the sum of these
variations, which is formula (2) taken as the definition. `HasFinitePerimeter E`
requires null measurability and finiteness of this sum before passing to the
real-valued `perimeter E`, and `deficit E = perimeter E - n`. The
reduced-boundary representation recalled in the introduction is background
and is not formalized.

For every integer `n ≥ 2` and every null-measurable `E : Set (Fin n → ℝ)`
with Lebesgue volume one and finite perimeter, the four target propositions
in `CubeWulffV2/Target.lean` state:

```text
MainLowerBound:      alpha n E ^ 2 / (4 n) ≤ deficit E                                     -- (4)
MainLowerBoundSharp: for every b with (1 - e^{-t})² ≤ b t for all t > 0,
                     alpha n E ^ 2 ≤ (2(n+1) + 4b(n-1)) * deficit E                        -- (6), first inequality
SmallAsymmetry:      alpha n E ≤ √(2n D) + 2n D  and
                     (1/(2n)) (2 alpha / (1 + √(1 + 4 alpha)))² ≤ D,   D = deficit E       -- (8), (9)
MainSharpness:       every c with c alpha² ≤ deficit on all such E satisfies
                     c ≤ n / (8 ⌊n²/4⌋), c ≤ 1/(2n) for even n, c ≤ n/(2(n²-1)) for odd n
```

`TheoremOne` is `MainLowerBound ∧ MainLowerBoundSharp ∧ MainSharpness`.

**The constant b.** The paper defines `b` in (5) as a maximum and states (6)
with this constant. `MainLowerBoundSharp` is instead quantified over every
admissible constant `b`, that is every `b` with `(1 - e^{-t})² ≤ b t` for
all `t > 0`. The two forms are equivalent, because the constant of (5) is
the least admissible one. `entropyConstant` is defined as the supremum of
`(1 - e^{-t})²/t` over `t > 0`. `CubeWulffV2/EntropyConstantMax.lean`
proves that the supremum is attained (`entropyConstant_isGreatest`), that
it is admissible and is the least admissible constant, and that
`0.4072 < b ≤ 12/25 < 1/2`. `mainLowerBound_entropyConstant` in
`CubeWulffV2/MainConstant.lean` states both inequalities of (6) with this
constant. The decimal approximations for `b`, `t_*` and `3 + 2b`, and the
characterization `e^t = 1 + 2t` of the positive maximizer, are outside the
formal scope. The proof of (4) uses the explicit admissible constant
`12/25` (`entropyConstantBound_twelve_twentyFifths`).

## Manuscript coverage

[formalization.yaml](formalization.yaml) has one entry for every numbered
theorem, lemma, proposition and remark of the manuscript, including those of
the appendix, and entries for the main displayed equations. Each entry names
the Lean declarations and their status:

- `proved`: the stated Lean result is proved without an external premise.
  The entries describe any restrictions of scope or changes of formulation.
- `conditional`: the Lean signature takes an external result or Theorem 2
  as a hypothesis.
- `definition`: the item is a definition of the formalization.
- `not formalized`: there is no Lean counterpart.

The three external inputs are:

1. `CubeParallelCoareaLaw n`, the cube case of Lemma 3 of Barchiesi and
   Julin with the distributional perimeter. It is used for (42), (43),
   Theorem 2, the corollary (11) and the forward transfer in Remark 4.
2. The closed-cube outer Minkowski-content identity for bounded Lipschitz
   open sets. It is used only for the pointwise converse in Remark 4.
3. `QuantitativeWulff d (fmpConstant d)` for `d ≥ 2`, the quantitative Wulff
   inequality of Figalli, Maggi and Pratelli in dimension `d`, stated for the
   distributional anisotropic perimeter of the appendix. It is used for
   Theorem 3 (the stability inequality (45)), Lemma 7 and Step 1 of the
   proof of Theorem 3. For `d = 1` it is proved.

Each is a hypothesis in the Lean signatures, never an axiom.

**Unconditional:** Theorem 1, Proposition 1, Lemmas 1–5, Proposition 2,
attainment of the maximum in (5), equations (6)–(9), the equality case, the
sharpness examples for Theorems 1 and 2, the implication (10) ⇒ (11), and
the converse by regular approximation in Remark 4. In the appendix, this
includes Theorem 3 for `d = 1`, the sharpness assertion
of Theorem 3 for even `m` in every `d`, Lemma 6 for bounded Borel sets, the
normalized-indicator case of Lemma 8 described below, Steps 2 and 3 of the
proof, the cube case and the bounds `1/108 < c_1 < 1/4`.

**Not formalized:**

- Remark 6, on the normalizations in Theorem 3 (translation of a factor,
  invariance under invertible linear maps, sets of arbitrary volume, factors
  of different dimensions), apart from the homogeneity
  `P_K(rE) = r^(N-1) P_K(E)` (`anisoPerimeter_smul`).
- The comparison of the two proofs in Remark 7. Its last sentence,
  `c_1 < 1/4`, is proved.
- Remark 1, the probabilistic interpretation of `S`, `H` and `T`.
- Remark 2, the computation of `S`, `H`, `T` and `w` for a single box and the
  asymptotic equality along `R_ε`.
- Remark 3, on the history of the paper. The first version is formalized in
  a separate package; see [Relation to the first formalization](#relation-to-the-first-formalization).
- Lemma 8 for arbitrary probability densities `q` and the case of infinite
  relative entropy.
- The figure, the cited inequality (1), and the remarks after Theorem 1 and
  Proposition 1 that are not numbered results (the decimal approximations,
  the characterization of `t_*`, the coefficient for `alpha ≤ a`, and the
  comparison of (9) with (4) at `2 - √2`).

### Equation-by-equation coverage

A proof can establish a numbered result while using different intermediate
estimates. The table says where that happens and which statements take an
external premise.

| Equations | Coverage in Lean |
|---|---|
| (1) | Cited result (Figalli–Maggi–Pratelli). Its cube case with `C(n) = 4n²` is (7). In dimension `d ≥ 2`, for Wulff shapes of unit volume, it is the premise `QuantitativeWulff` of Theorem 3. |
| (2)–(3) | `perimeterENN` takes (2) as the definition of perimeter. `alpha` is (3). |
| (4)–(6) | `mainLowerBound`, `mainLowerBoundSharp` (for every admissible `b`) and `mainLowerBound_entropyConstant` (both inequalities with the constant of (5)). The properties of `b` in (5) are in `EntropyConstantMax`. |
| (7) | `normalized_scaled_stability`, with `A_{Qₙ}(E) = cubeMismatch n E a / aⁿ` for `|E| = aⁿ`, using `perimeter_dilateSet`. |
| (8)–(9) | `smallAsymmetry` proves both forms. |
| (10)–(11) | `theoremTwo_of_coarea` and `theoremTwoVolumeCorollary_of_coarea` take the coarea premise. The implication from (10) to (11) and the even-dimensional sharpness example are unconditional. |
| (12)–(14) | `deficit` is (12). `alpha_lipschitz` is (13) and `alpha_le_two_mul_one_sub_inter` is (14). |
| (15) | `RectangularGrid.facePerimeter_eq_sum_runArea` (half the exposed area is `∑ Mᵢ`) and `RectangularGrid.perimeter_realize_eq_facePerimeter` (the distributional perimeter of a union of grid cells is half its exposed area). |
| (16)–(22) | Definitions in `EntropyGrid`: `runLength` (`|Cᵢ(x)|`), `runArea` (`Mᵢ`, defined by (18)), `marginal` (`p_B`), `entropyS`, `entropyH`, `entropyT`. The entropy integrals are finite sums over grid cells. The Fubini identities (17) and (20) appear as finite reindexings inside proofs. `T` is defined in the form (22); the form in (21) is not stated separately. |
| (23)–(26) | `RectangularGrid.entropy_budget` is (23). The claim (24) and the chain rule (25)–(26) are private lemmas of `EntropyBudget`, proved by a different route (see below). |
| (27)–(28) | `excess` is `w`. `RectangularGrid.excess_sq_le` is (28), proved with `discretePinsker`. |
| (29)–(32) | `RunOverlap` proves (30)–(32) and the existence of a good choice of runs; `RectangularGrid.exists_translatedCube_inter_ge` is the geometric step. Combined with (14) they give (29) inside `RectangularGrid.entropy_stability`; there is no separate theorem for (29). |
| (33)–(36) | `IsFiniteBoxUnion.entropy_stability` is (33)–(34) for every admissible `b`. `one_sub_exp_neg_sq_le` is (35); (36) is a step in `entropy_algebra`. |
| (37)–(40) | `lemmaSix` is Lemma 4. Lean averages and thresholds on finite uniform grids inside a large box rather than on the whole-space grid; see below. |
| (41) | `union_radius`. |
| (42)–(44) | (42) and (43) are conditional on the coarea premise. (44) is `alpha_div_le_asymmetryRadiusDeficit`, unconditional. |
| (45) | Theorem 3. `products_stability` takes the FMP premise; `products_stability_one` (`d = 1`) is unconditional. `theoremThree` adds the unconditional sharpness part (`products_sharpness`). |
| (46) | `setLIntegral_eq_lmarginal_mul_volume_section`, `setLIntegral_comp_eval` and `integral_blockMarginal`, with Mathlib's marginal integrals. |
| (47) | `Products.summed_deficit_identity` gives the identity for bounded Borel sets, with the weighted section integrals written over `E`. `integral_sectionDeficit` is the blockwise identity used in Step 1. |
| (48) | `entropy_first` (`Iᵢ ≥ 0`) and `entropy_chain` (`Iᵢ ≤ J`), for bounded Borel sets, with the integrals written over `E`. |
| (49) | Two inequalities, `blockPerimeter_le_slicedPerimeter` and `slicedPerimeter_le_blockPerimeter`, with `anisoPerimeter_pi_eq_sum_blockPerimeter` for `h_K(ν) = ∑ h_{K_i}(νᵢ)`. |
| (50) | `ProductEntropy.logInt_step`, proved with `log x ≤ x − 1`; the telescoping is `ProductEntropy.logInt_telescope`. |
| (51)–(52) | Definitions `fmpConstant` and `fitConstant`. |
| (53)–(54) | `fit_inequality` (Lemma 7) applies to Borel sets `F` and takes `QuantitativeWulff d (fmpConstant d)`. For `d = 1`, `quantitativeWulff_one` supplies this premise. |
| (55) | `tilt_inequality`, for `q` the normalized indicator of a measurable set `S` of finite positive measure, with `p > 0` almost everywhere on `S` and `log p` integrable there. |
| (56) | `block_estimate` for each block. The sum over the blocks and the Cauchy–Schwarz step are inside `products_stability_of_bounded`. |
| (57)–(58) | `products_algebra`. `productConstant` is (58); `productConstant_pos`, `productConstant_one_gt`, `productConstant_one_lt`. |

## Finite unions of boxes: the entropy argument (Sections 2–3)

A finite union of open boxes agrees up to a null set with a union of cells
of a rectangular grid (`IsFiniteBoxUnion.exists_grid_realization`). The Lean
proof of Proposition 2 works with a finite set `A` of cells of a grid `G`.
The interval `Cᵢ(x)` of the paper is the maximal run of occupied cells
through the cell of `x` along the grid line in direction `e_i`. Two
intervals of a section with a common endpoint form a single run, as in the
paper's definition of `𝒞ᵢ(y)`. The entropy integrals on a finite box union
are sums over cells, weighted by cell volumes. The random choice of intervals in
the proof of Lemma 3 becomes a finite product of weights on cells
(`runWeight`, `tupleWeight`). The averaging argument becomes the existence of
one choice of runs that is at least as good as the weighted average.

| Manuscript result | Lean declaration in the `CubeWulffV2` namespace |
|---|---|
| (14) | `alpha_le_two_mul_one_sub_inter` |
| (15) | `RectangularGrid.facePerimeter_eq_sum_runArea` together with `RectangularGrid.perimeter_realize_eq_facePerimeter` |
| Lemma 1, (23) | `RectangularGrid.entropy_budget` |
| Lemma 1, `Pₙ(E) ≥ n` | `deficit_nonneg`, for all unit-volume sets of finite perimeter |
| Lemma 2, (28) | `RectangularGrid.excess_sq_le`, using `discretePinsker` |
| Lemma 3, (30)–(32) | `RectangularGrid.sum_runWeight_ite_mem_run`, `sum_runWeight_mul_runLength`, `sum_runWeight_mul_max_sub_one`, `exp_neg_entropyS_sub_entropyT_le_sum_boxMass`, `sum_tupleWeight_mul_boxCut` |
| Lemma 3, (29) | `RectangularGrid.exists_runs_overlap` and `RectangularGrid.exists_translatedCube_inter_ge`, combined with (14) in the proof of `RectangularGrid.entropy_stability` |
| Proposition 2, (33)–(34) | `RectangularGrid.entropy_stability`, `IsFiniteBoxUnion.entropy_stability` (for every admissible `b`); scalar algebra in `entropy_algebra` |
| Passage to general sets | `entropy_stability` in `Main.lean`, along the approximants of Lemma 4 and using (13) |

Where the Lean proof differs from the paper:

- **Lemma 1.** `H ≤ S`, `S ≤ D` and `T ≥ 0` are proved with
  `log x ≤ x - 1` in place of Jensen's inequality. The claim (24) is not
  proved by Jensen's inequality for `-s log s`. For each cell the proof
  applies `log x ≤ x - 1` to the ratio `p_{A∪{j}} |C_j| / p_A`. It then
  bounds the cell-weighted sum of these ratios by one, using an involution
  that exchanges a cell with another cell of the same run. The telescoping
  over an enumeration of the coordinates is the same as in the paper.
- **Lemma 2.** Mathlib has no Pinsker inequality. `DiscretePinsker.lean`
  proves it for finite weighted sums, in the form used in the proof, from
  the scalar inequality `(x-1)² ≤ (4/3 + 2x/3)(x log x - x + 1)`.
- **Lemma 3.** Instead of integrating against the product measure `μ`, the
  proof shows that the weighted average of
  `|E ∩ B_C| - ∑ᵢ (|Cᵢ| - 1)₊ ∏_{j≠i} |C_j|` is at least
  `e^{-S-T} - e^{-S} w`, and then picks one choice `C` attaining the bound.

## Lemma 4

`CubeWulffV2.lemmaSix` in `CubeWulffV2/StrictApproximation.lean` proves
Lemma 4 (the name is kept from the first formalization, where this was
Lemma 6). For every set of finite volume and finite perimeter in dimension
`n ≥ 1` there are finite unions of open axis-parallel cubes whose symmetric
differences with the target tend to zero in volume and whose distributional
perimeters converge to the perimeter of the target. If the target has
volume one, every approximant has volume exactly one.

The proof follows the paper: cell averages, thresholds, an averaged choice
of one threshold, lower semicontinuity, and a dilation to fix the volume.
Lean uses finite uniform grids inside a large box. It proves the threshold
coarea formula on the grid exactly (`RectangularGrid.integral_facePerimeter_threshold`)
and controls the mass and exposed faces near the boundary of the box. The
whole-space averaging operator and the global identities (38)–(40) have no
literal counterparts. The translation estimate behind (38) is
`symmDiff_translate_coordinate_le`.

## Section 4: Lemma 5, Theorem 2 and its premise

`CubeWulffV2.union_radius` proves (41) for the given Lebesgue-measurable
representative of a unit-volume set. For every `ρ > 0` with finite expansion
volume, put `F = E + ρQₙ` and `a = |F|^(1/n)`. Then

```text
ρ + (1 + α(E)/2)^(1/n) ≤ a (1 + α(a⁻¹F)/2)^(1/n).
```

The Brunn–Minkowski input is `volume_add_scaledCube_rpow_lowerBound`.
`parallelVolumeRadius_growth` and `monotoneOn_parallelRadiusExcess` give
`a_v ≥ a_u + v - u` and the monotonicity of `h_ρ = a_ρ - 1 - ρ` on `[0,r]`,
allowing a jump at zero.

`CubeWulffV2.TheoremTwo : Prop` states (10) for every `n ≥ 2`, every
null-measurable `E` of volume one and every `0 < t < 1`, in extended volume:

```text
1 + t(1−t) αₙ(E)² / (64 n²) ≤ |(1−t)E + tQₙ|^(1/n).
```

`CubeWulffV2.theoremTwo_of_coarea` proves it assuming `CubeParallelCoareaLaw n`
for every `n ≥ 2`. For every null-measurable set `F` of finite volume and
every `r > 0` with `|F + rQₙ| < ∞`, this premise states

```text
|F| + ∫₀ʳ Pₙ(F + ρQₙ) dρ ≤ |F + rQₙ|.
```

It is the cube case of [Barchiesi and Julin, Lemma 3, p. 8](https://arxiv.org/pdf/1608.07990#page=8),
with the distributional perimeter.

From this premise, `ae_parallelRadiusExcess_deriv_ge_of_coarea` proves that
for almost every `ρ ∈ (0,r)` the set `E_ρ` has finite perimeter and
`h′_ρ ≥ Pₙ(E_ρ)/(n a_ρ^(n−1)) − 1 ≥ α(a_ρ⁻¹E_ρ)²/(4n²)`, which is (43) with
(7). The paper proves the first inequality by a perturbation of the identity
and a Jacobian expansion; that argument is not formalized. In the
small-excess case, `parallel_asymmetry_lowerBound` gives
`α(a_ρ⁻¹E_ρ) ≥ α(E)/(4(1+ρ))` by Lemma 5 and (44). Then
`mul_radius_div_one_add_le_of_ae_deriv` integrates the derivative bound and
gives (42), `h_r ≥ α(E)² r / (64 n² (1+r))`. The large-excess case follows
from (44) directly. Taking `r = t/(1−t)` gives (10).

`theoremTwoVolumeCorollary_of_theoremTwo` derives (11) from (10)
unconditionally, and `theoremTwoVolumeCorollary_of_coarea` gives, under the
same premise, for every `r > 0`

```text
(1+r)^n + r (1+r)^(n−2) αₙ(E)² / (64 n) ≤ |E + rQₙ|.
```

## Sharpness and Remarks 4–5

For Theorem 1, `mainSharpness` is witnessed by centered bipartite boxes in
every dimension. `evenBox_asymmetry_sq_div_deficit_tendsto` and
`oddBox_asymmetry_sq_div_deficit_tendsto` give the limits `2n` and
`2(n²−1)/n` of `α²/(P−n)` along the box families `R_ε` of the paper. The
even-dimensional deficit `n (cosh ε − 1)` follows from
`perimeter_centeredBox_eq_sum_inv` and `deficit_bipartiteBoxPos_eq`.

For Theorem 2, fix `0 < t < 1` and even `n ≥ 2`. `volumeRadius_bmSharpnessBox`
gives the volume radius `√(1 + 2t(1−t)(cosh ε − 1))` of the interpolated box,
and `tendsto_bmSharpnessRatio` gives the limit `1/(2n²)` of the ratio in the
paper. `bm_quadratic_coefficient_le` bounds every admissible coefficient by
`1/(2n²)`, and `bm_no_positive_coefficient_of_power_lt_two` rules out every
positive coefficient for a power `p < 2` of the asymmetry. These are
unconditional.

**Remark 4.** `scaledStabilityCoefficient_le_sharpness` bounds every
admissible coefficient `κ` in (7) by `1/(8⌊n²/4⌋)`, unconditionally.
`stabilityCoefficientTransfer_of_coarea` transfers `κ` to `κ/16` in (10),
assuming the coarea premise. For the converse:

- `deficit_ge_of_smallRadiusGap` takes the closed-cube outer Minkowski-content
  identity for one bounded open set `E`.
  `boundedLipschitz_deficit_ge_of_smallRadiusGap` takes that identity for all
  bounded Lipschitz open sets of the given dimension as a hypothesis
  ([Chambolle, Lisini and Lussardi, Theorem 3.4 and Remark 3.6](https://arxiv.org/pdf/1203.5190#page=7)).
  The passage from the closed to the open cube is proved.
- The last sentence of the remark says that general sets need regular
  approximants. `deficit_ge_of_uniform_smallRadiusGap` proves that a
  small-radius coefficient on all unit-volume grid unions gives the same
  perimeter coefficient for every unit-volume set of finite perimeter. It
  uses `RectangularGrid.volume_cubeExpansion_realize_le` and strict
  approximation, and needs no external content formula.
  `deficit_ge_of_theoremTwoVolumeCorollary` applies it to (11), taken as a
  hypothesis, and obtains `1/(64 n)`.
  `cube_parallelSet_representative_example` shows that adding a countable
  dense null set to a cube makes every positive expansion the whole space.

**Remark 5.** From `TheoremTwo`, `brunnMinkowskiNormalized_volumeRatio_of_theoremTwo`
gives the bound with weight `s/(1+s)²`. `relativeBrunnMinkowskiDeficit_orientedCube_of_theoremTwo`
gives the denominator `256 n² max(σ,1/σ)^(1/n)`, `σ = |K|/|L|`, for every
measurable `K` of finite positive volume and every open cube `L` of positive
side, translated and transformed by a volume-preserving linear map.

## Appendix A: Cartesian products (Theorem 3)

The appendix is formalized in [`CubeWulffV2/Products`](CubeWulffV2/Products).
The entry point is `CubeWulffV2/Products/ProductsTheorem.lean`.

**Definitions** (`Products/Defs.lean`). The ambient space is
`ProdSpace d m = Fin m → Fin d → ℝ`, that is `ℝ^N = (ℝ^d)^m` with `N = d m`,
and `Block d = Fin d → ℝ`. `IsWulffShape K` means that `K` is open, bounded,
convex and contains `0`. The divergence of a vector field is the trace of its
derivative, and

```text
anisoPerimeter K E = sup { ofReal (∫_E div X) : X ∈ C¹, compact support, X(x) ∈ closure K for all x }.
```

This is a distributional definition of `P_K`. With the paper's convention
`Dχ_E = −ν_E H^{N−1}⌞∂*E` it is the dual form of `∫_{∂*E} h_K(ν_E) dH^{N−1}`,
but the reduced-boundary formula is not formalized. For the cube,
`anisoPerimeter_cube` proves `P_{Qₙ} = Pₙ`, with the perimeter of
`Target.lean`. The asymmetry is `anisoAsymmetry K E = inf_z |E △ (z + K)|`,
and `δ_K(E) = P_K(E)/N − 1`. The constants are `tiltConstant` (`γ`),
`fmpConstant` (`C_0(d)`, (51)), `fitConstant` (`Λ_d`, (52)) and
`productConstant` (`c_d`, (58)).

**Theorem 3.** `CubeWulffV2.theoremThree` states, for every `d ≥ 1` and
under the premise `QuantitativeWulff d (fmpConstant d)`:

```text
∃ c > 0 (namely productConstant d), ∀ m ≥ 1, ∀ K = K_1 × ⋯ × K_m with IsWulffShape K_i and |K_i| = 1:
  for every null-measurable E ⊂ ℝ^N with |E| = 1 and P_K(E) < ∞:
      c / N² · A_K(E)² ≤ P_K(E)/N − 1                                                      -- (45)
  and, if m is even, every c' with c' A_K(E)² ≤ P_K(E)/N − 1 for all such Borel E
      satisfies c' ≤ 1/(2N²).
```

`CubeWulffV2.theoremThree_one` is the same statement for `d = 1` with no
premise, because `quantitativeWulff_one` proves
`QuantitativeWulff 1 (fmpConstant 1)`.

**The premise.** `QuantitativeWulff d C` states that for every Wulff shape
`L ⊂ ℝ^d` with `|L| = 1` and every Borel `F` with `0 < |F| < ∞` and
`P_L(F) < ∞`, with `r = |F|^(1/d)`,

```text
(inf_z |F △ (z + rL)|)² ≤ C² |F|² (P_L(F) / (d |F|^((d−1)/d)) − 1).
```

For `d ≥ 2` and `C = C_0(d)` this transcribes
Figalli, Maggi and Pratelli (*Invent. Math.* 182, 2010), Theorem 1.1 and
eq. (1.12), in squared form; the squared form also contains the Wulff inequality
`δ_L(F) ≥ 0`. FMP state their theorem for the perimeter defined on the
reduced boundary. The identification of that perimeter with the
distributional `anisoPerimeter` is standard but not formalized, so the
premise is FMP's theorem for this definition of `P_K`.

| Manuscript result | Lean declaration in the `CubeWulffV2` namespace | Status |
|---|---|---|
| Theorem 3, (45) and sharpness | `theoremThree` | conditional on the premise |
| Theorem 3, (45) | `products_stability` | conditional on the premise |
| Theorem 3 for `d = 1` | `theoremThree_one`, `products_stability_one`, `quantitativeWulff_one` | unconditional |
| Theorem 3, sharpness for even `m` (Step 3) | `products_sharpness`, using `anisoPerimeter_self_le`, `anisoPerimeter_smul`, `ProductsSharpness.slicedPerimeter_pi` | unconditional |
| Step 1 (bounded Borel sets) | `products_stability_of_bounded` | conditional on the premise |
| Step 1, `A_K(E) ≤ 2 ∑ τᵢ` | `anisoAsymmetry_le_two_mul_sum_marginalOutside` | unconditional |
| Step 1, one block, towards (56) | `block_estimate` | conditional on the premise |
| Step 1, (57)–(58) | `products_algebra` | unconditional |
| Step 2 (removal of boundedness) | `exists_bounded_unit_approx`, with `abs_anisoAsymmetry_sub_le` | unconditional |
| Fubini identities (46) | `setLIntegral_eq_lmarginal_mul_volume_section`, `setLIntegral_comp_eval`, `integral_blockMarginal` | unconditional |
| Lemma 6, sections of finite perimeter over the complementary coordinates | `Products.ae_finite_perimeter_over_complementary_base` | unconditional for bounded Borel sets |
| Lemma 6, (49) | `anisoPerimeter_pi_eq_sum_blockPerimeter`, `blockPerimeter_le_slicedPerimeter`, `slicedPerimeter_le_blockPerimeter`, `measurable_anisoPerimeter_blockSection` | unconditional |
| Lemma 6, (47) | `Products.summed_deficit_identity`, using `integral_sectionDeficit` block by block | unconditional for bounded Borel sets |
| Lemma 6, (48) and (50) | `entropy_first`, `entropy_chain`, `ProductEntropy.logInt_step` | unconditional |
| Lemma 7, (53) for Borel sets | `fit_inequality` | conditional on the premise, supplied for `d = 1` |
| Lemma 7, (54) for `d = 1` | `quantitativeWulff_one` | unconditional |
| Lemma 8, (55), normalized indicator with integrable `log p` | `tilt_inequality` | unconditional in this case |
| Sentence after the definitions (`K = Q_N`) | `anisoPerimeter_cube`, `anisoAsymmetry_cube`, `isWulffShape_cube` | unconditional |
| Sentence after Theorem 3, `c_1 > 1/108` | `productConstant_one_gt` | unconditional |
| Remark 7, `c_1 < 1/4` | `productConstant_one_lt` | unconditional |
| Remark 6 | `anisoPerimeter_smul` (homogeneity only) | otherwise not formalized |

Where the Lean proof differs from the paper:

- **Perimeter.** `P_K` is distributional, and the FMP premise is stated for
  this definition (see above).
- **Slicing (49).** For bounded Borel sets, the two inequalities identify
  each block perimeter with the integral of the perimeter of its sections.
  Fubini bounds the block perimeter by the integral over sections. The
  reverse inequality glues near-optimal fields using a countable norming
  family (`exists_countable_norming_family`). The reduced-boundary and
  normal statements used in the paper remain outside the formal scope.
- **Decomposition (47).** `Products.summed_deficit_identity` combines
  the blockwise identities and both slicing inequalities. It states
  `D = J + d ∑ᵢ ∫_E [ψ(aᵢ) + aᵢδᵢ]` for bounded Borel sets of unit volume
  and finite distributional perimeter. Step 1 of the formal stability proof
  only uses `D₁ − J = d ∑ᵢ ∫_E [ψ(aᵢ) + aᵢδᵢ]` and `D₁ ≤ D`, where
  `D₁ = ∑ᵢ ∫ P_{K_i}(E^i_y) dy − N`.
- **Entropy inequalities (48) and (50).** They are proved with
  `log x ≤ x − 1` instead of the concavity of `−s log s`. The integrals of
  Lemma 6 and Step 1 are written over `E` (`∫_E log vᵢ` for
  `∫ vᵢ log vᵢ dy`, and similarly for `pᵢ`).
- **Lemma 8.** `tilt_inequality` works on a measure space with nonnegative
  integrable probability density `p`, measurable `G`, and
  `q = χ_S / μ(S)` for a measurable set `S` of finite positive measure. It
  assumes `p > 0` almost everywhere on `S` and `log p` integrable over `S`,
  as in the application to the sections in Step 1.
- **Lemma 7.** For Borel `F` of positive finite volume and finite
  distributional perimeter, `fit_inequality` proves (53) multiplied by
  `|F|` and the nonnegativity of `ψ(a) + aδ`, using `QuantitativeWulff`.
  In `d = 1`, `quantitativeWulff_one` supplies that input using `P_L(F) ≥ 1`
  and `P_L(F) ≥ 2` unless `F` is a.e. an interval
  (`OneDim.one_le_anisoPerimeter`, `OneDim.two_le_anisoPerimeter`). It does
  not describe `F` as a finite union of intervals.
- **Step 2** uses a smooth cutoff and a selection of radii instead of the
  Gauss–Green formula on balls.
- **Step 3** bounds `P_K(R_t) ≤ N cosh t` from above, by the slicing upper
  bound, `P_L(L) ≤ d|L|` (`anisoPerimeter_self_le`, from the gauge of `L`
  and integration by parts for Lipschitz functions) and homogeneity. It also
  bounds `A_K(R_t) ≥ 2(1 − e^{−Nt/2})` from below. The equality case of the
  Wulff inequality is not needed.
- **Cube case.** `anisoPerimeter_cube` and `anisoAsymmetry_cube` are stated
  for the cube of Theorem 1 in `Fin n → ℝ`, not in `ProdSpace 1 n`.

| Module | Content |
|---|---|
| `Defs` | Definitions, constants and the premise `QuantitativeWulff`. |
| `Basics` | Elementary properties of the divergence, `P_K`, `A_K`, sections and the constants. |
| `Fubini` | The identities (46) with marginal integrals. |
| `Scaling` | `anisoPerimeter_smul`. |
| `WulffShapePerimeter` | `anisoPerimeter_self_le`: `P_L(L) ≤ d|L|`. |
| `BlockSplit` | `P_K` as a sum of block perimeters. |
| `SliceUpper`, `NormingFamily`, `SliceLower` | The two inequalities in (49). |
| `DeficitIdentity` | (47) block by block. |
| `LemmaSix` | Complementary-base section finiteness and the summed identity (47). |
| `ProductEntropy` | (48) and (50). |
| `OneDim` | `quantitativeWulff_one`. |
| `Fit` | Lemma 7. |
| `Tilt` | Lemma 8 for normalized indicators with finite relative entropy. |
| `MarginalTransport` | `A_K(E) ≤ 2 ∑ τᵢ`. |
| `BlockEstimate` | Lemmas 7 and 8 on the sections of one block, integrated. |
| `ProductsAlgebra` | Scalar conclusion of Step 1. |
| `BoundedCase` | Step 1. |
| `Truncation` | Step 2. |
| `Sharpness` | Step 3. |
| `CubeCase` | The cube case and the bounds on `c_1`. |
| `ProductsTheorem` | Theorem 3. |

## Qualitative Brunn–Minkowski bound

The qualitative volume bound in Lemma 5 uses the proof of Prékopa–Leindler
in [`CubeWulffV2/PrekopaLeindler`](CubeWulffV2/PrekopaLeindler). The six
modules adapt the Apache-2.0 formalization by Scott Armstrong, Tuomo Kuusi
and Amélie Loher to the project's namespace and coordinate space.
`CubeBrunnMinkowski.lean` also adapts their positive-volume argument to sums
with an open cube. Mathlib is the library's only direct package dependency.
[Original Prékopa–Leindler proof](https://github.com/scottnarmstrong/EllipticRegularityLean/tree/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/FunctionalInequalities/PrekopaLeindler)
and [Brunn–Minkowski argument](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/FunctionalInequalities/BrunnMinkowski/Core.lean).

## Relation to the first formalization

The first version of the paper proves (4) with the constant `1/(72 n)` by
induction on the dimension. It is formalized in the separate Lake package
[`../../v1/lean`](../../v1/lean) (library and namespace `CubeWulff`). This package
does not depend on it.

Seventy-eight module names of `CubeWulffV2`, and the six Prékopa–Leindler
modules, come from the first package. They include the distributional
perimeter and its grid computation, the BV translation estimate, grid
averaging and threshold coarea, the approximation lemma, the box sharpness
examples, the equality case and the Section 4 machinery. Sixty-one of the
seventy-eight are identical up to the namespace, and seventeen were edited.
`Target` and `Main` were rewritten for the new Theorem 1 and Proposition 1.
`BoxUnionGrid`, `GridReduction` and `OneSidedRecovery` lost the declarations
that served the induction. The Section 4 modules, the scaled form (7) and
Remarks 4–5 were updated for the new constants: `4n²` in (7), `64 n²` in
(10), `64 n` in (11) and `256 n²` in Remark 5, instead of `72 n²`,
`1152 n²`, `1152 n` and `4608 n²`. The remaining edits are in docstrings.

The fourteen new modules for the main body are `EntropyGrid`, `RunBasics`,
`RunPerimeter`, `EntropyBudget`, `DiscretePinsker`, `ExcessBound`,
`RunOverlap`, `RunBoxGeometry`, `AsymmetryOverlap`, `EntropyAlgebra`,
`EntropyConstant`, `EntropyConstantMax`, `BoxStability` and `MainConstant`.
The 23 modules of `Products/` for the appendix are also new. The induction
on the dimension (box stacks, prisms, the gluing lemma, the scalar
aspect-ratio estimates and the one-dimensional base case) is not carried
over.

The first formalization derived Theorem 1 from a one-sided recovery sequence.
Here `entropy_stability` passes to the limit along the strict approximants
of Lemma 4, as the paper does. The modules `OneSidedRecovery` and
`GridReduction` remain only as ingredients of the grid construction used in
Lemma 4.

## Proof structure

| Stage | Principal modules and result |
|---|---|
| Definitions | `Target`, `Asymmetry`, `AsymmetryAE`, `PerimeterCalculus`, `ScaledAsymmetry`: test functions, directional variations, perimeter, asymmetry and the target propositions. |
| Grid unions | `RectangularGrid`, `BoxUnionGridGeometry`, `BoxUnionGrid`, `FiniteCubeUnion`, `GridDistributionalPerimeter`, `GridPerimeterEquality`: finite unions of boxes as unions of grid cells, and their distributional perimeter as half the exposed area. |
| Entropy quantities | `EntropyGrid`, `RunBasics`, `RunPerimeter`: runs, marginals, `Mᵢ`, `S`, `H`, `T`, `w`, and (15). |
| Lemmas 1–3 | `EntropyBudget`, `DiscretePinsker`, `ExcessBound`, `RunOverlap`, `RunBoxGeometry`, `AsymmetryOverlap`. |
| Proposition 2 | `EntropyAlgebra`, `EntropyConstant`, `BoxStability`. |
| Constant of (5) | `EntropyConstantMax`, `MainConstant`. |
| Translation estimate | `RecoveryAnalytic`, `SmoothDuality`, `SmoothTestApprox`, `BoundedApproximation`, `SignDuality`, `IndicatorTranslation`, `BVTranslation`: `|E △ (E + h e_i)| ≤ h |D_i χ_E|(ℝⁿ)`. |
| Grid averaging and coarea | `GridAveraging`, `UniformGridNeighbor`, `GridThreshold`, `GridFaceCoarea`, `GridThresholdError`, `ThresholdCoarea`. |
| Boundary faces and density | `UniformFaceBound`, `UniformBoundaryCost`, `UniformGridBoundary`, `UniformGridTail`, `GridDensityGeometry`, `GridMeshSandwich`, `GridDensity`. |
| Lemma 4 | `GridThresholdSelection`, `OneSidedRecovery`, `GridReduction`, `GridRecoveryConstruction`, `GridRecovery`, `GridScaling`, `SetScaling`, `PerimeterScaling`, `PerimeterSemicontinuity`, `DilationContinuity`, `StrictApproximation`. |
| Theorem 1 and Proposition 1 | `Main`, together with `BoxGeometry`, `BoxPerimeter`, `Sharpness`, `GeometricSharpness`, `CenteredBoxPerimeter`, `BoxSharpnessLimits` for sharpness, and `TranslationGeometry`, `TranslatedCubeDistance`, `AsymmetryRigidity`, `WulffEquality`, `ScaledStability` for the equality case and (7). |
| Section 4 | `PrekopaLeindler/*`, `CubeBrunnMinkowski`, `ConcentrationGeometry`, `ConcentrationInterpolation`, `ParallelCube`, `UnionRadius`, `ParallelRadius`, `ParallelCoarea`, `CoareaSlope`, `ParallelPerimeterLimit`, `ParallelRadiusDerivative`, `RadiusAsymmetryTransfer`, `RadiusExcessIntegral`, `TheoremTwo`, `TheoremTwoRescaling`, `TheoremTwoConclusion`, `StabilityCoefficientTransfer`, `TheoremTwoSharpness`. |
| Remarks 4–5 | `SmallRadiusConverse`, `GridOuterContent`, `GridExpansionPolynomial`, `SmallRadiusApproximation`, `ParallelRepresentativeExample`, `BrunnMinkowskiVolumeRatio`, `OrientedCubeBrunnMinkowski`. |
| Appendix A | `Products/*`; see [Appendix A](#appendix-a-cartesian-products-theorem-3). |

## Reproducibility

```sh
lake exe cache get
lake build
lake env lean CubeWulffV2/Audit.lean
ruby scripts/check-manuscript-coverage.rb
```

`CubeWulffV2/Audit.lean` contains selected `#check` and `#print axioms`
commands for library results.

The coverage check resolves each listed Lean name through its recorded module
and through `import CubeWulffV2`. It checks that a listed proof of a target
proposition concludes with that target and rejects any transitive axiom
outside `propext`, `Classical.choice` and `Quot.sound`. By default it also
requires the TeX source in the folder above to check numbered results and labels against
the manifest. The manifest entries describe the mathematical correspondence
between the Lean declarations and the paper.

The TeX source is `../Cube_Wulff_stability_v2.tex`. With the option
`--lean-only` the command skips the TeX checks and runs all the Lean checks.

For a local HTML index after changing public imports, run the following from
`docbuild/`. Cleaning that package clears the previous index entries that
doc-gen4 would otherwise reuse.

```sh
lake clean docbuild
DOCGEN_SRC=file DISABLE_EQUATIONS=1 lake build CubeWulffV2:docs
```

## Palomar Registry

This repository is structured for submission to the [Palomar Registry](https://submit.palomar-registry.org/):

- `Challenge.lean`: standalone statement of Theorem 1 and Proposition 1
  (`mainLowerBound`, `mainLowerBoundSharp`, `smallAsymmetry`,
  `mainSharpness`, `theoremOne`) in the namespace `CubeWulffV2Challenge`,
  importing only Mathlib. Theorems 2 and 3 are not part of the Challenge.
- `Solution.lean`: proves the Challenge declarations using `CubeWulffV2`.
- `comparator.json`: Comparator configuration verifying `Solution` against
  `Challenge` at those five entry points using only
  `[propext, Quot.sound, Classical.choice]`.
- `formalization.yaml`: project metadata in `formalization.yaml` v0.4 format.
