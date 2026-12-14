module

public import CubeWulffV2.SmallRadiusConverse
public import CubeWulffV2.GridOuterContent
public import CubeWulffV2.GridPerimeterEquality
public import CubeWulffV2.StrictApproximation
public import CubeWulffV2.BoxUnionGrid
public import CubeWulffV2.AsymmetryAE
public import CubeWulffV2.TheoremTwoRescaling

@[expose] public section

namespace CubeWulffV2

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

/-- Compare the first-order lower and upper bounds for the volume of an expanded grid. -/
theorem RectangularGrid.deficit_ge_of_smallRadiusGap {n : ℕ} (G : RectangularGrid n)
    (A : Finset G.Index) (hvol : volume (G.realize A) = 1) {c : ℝ}
    (hgap : HasSmallRadiusGap (G.realize A) c) :
    c * alpha n (G.realize A) ^ 2 ≤ deficit (G.realize A) := by
  classical
  have hmesh : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a : G.Index, ∀ i, r / 2 < G.width a i := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro i
    have hw : 0 < 2 * G.width a i := mul_pos (by norm_num) (G.width_pos a i)
    filter_upwards [(eventually_lt_nhds hw).filter_mono nhdsWithin_le_nhds] with r hr
    linarith
  have hupper : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (cubeExpansion n (G.realize A) r) ≤ ENNReal.ofReal (G.expansionVolumeUpper A r) := by
    filter_upwards [hmesh, self_mem_nhdsWithin] with r hm hr
    exact G.volume_cubeExpansion_realize_le A hr hm
  let k := c * alpha n (G.realize A) ^ 2
  have hder := G.hasDerivAt_expansionVolumeUpper A
  have hzero : G.expansionVolumeUpper A 0 = 1 := by simp [G.expansionVolumeUpper_zero, hvol]
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < G.expansionVolumeUpper A r :=
    (hder.continuousAt.eventually (lt_mem_nhds (hzero ▸ zero_lt_one))).filter_mono nhdsWithin_le_nhds
  have hmodel : HasDerivAt (fun r : ℝ => (1 + r) ^ n + r * k) ((n : ℝ) + k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow n).fun_add ((hasDerivAt_id 0).mul_const k)
  have hle : (n : ℝ) + k ≤ G.facePerimeter A := by
    apply le_of_tendsto_of_tendsto (hmodel.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
      (hder.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [hgap, hupper, hpos, self_mem_nhdsWithin] with r hgapr hU hrU hr
    have hr' : 0 < r := hr
    have hlower := (ENNReal.ofReal_le_ofReal_iff hrU.le).mp (hgapr.trans hU)
    simp only [slope_def_field, hzero, add_zero, one_pow, zero_mul, sub_zero]
    apply div_le_div_of_nonneg_right _ hr'.le
    dsimp [k]
    linarith
  simpa only [deficit, G.perimeter_realize_eq_facePerimeter] using (le_sub_iff_add_le'.mpr hle)

/-- A uniform deficit bound on the unit-volume grid approximants passes to every
unit-volume set of finite perimeter with the same coefficient. -/
theorem deficit_ge_of_uniform_smallRadiusGap {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hgrid : ∀ (G : RectangularGrid n) (A : Finset G.Index), volume (G.realize A) = 1 →
      HasSmallRadiusGap (G.realize A) c)
    {E : Set (Space n)} (hE : HasFinitePerimeter E) (hvol : volume E = 1) :
    c * alpha n E ^ 2 ≤ deficit E := by
  obtain ⟨F, hF, hdist, hP, hV⟩ := lemmaSix hn hE (by simp [hvol])
  have hFvol := hV hvol
  have hFk (j : ℕ) : c * alpha n (F j) ^ 2 ≤ deficit (F j) := by
    obtain ⟨G, A, hA⟩ := (hF j).1.isFiniteBoxUnion.exists_grid_realization
    have hu := (measure_congr hA).trans (hFvol j)
    simpa only [alpha_eq_of_ae_eq hA, deficit_congr_ae hA] using
      G.deficit_ge_of_smallRadiusGap A hu (hgrid G A hu)
  have hdist' : Tendsto (fun j => (volume (F j ∆ E)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hdist
  have hα : Tendsto (fun j => alpha n (F j)) atTop (𝓝 (alpha n E)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using squeeze_zero (fun j => abs_nonneg (alpha n (F j) - alpha n E))
      (fun j => alpha_lipschitz n (hFvol j) hvol) hdist'
  exact le_of_tendsto_of_tendsto' ((hα.pow 2).const_mul c) (hP.sub_const _) hFk

/-- In particular (11) recovers a perimeter bound with its own small-radius
coefficient for every unit-volume finite-perimeter representative. -/
theorem deficit_ge_of_theoremTwoVolumeCorollary (h : TheoremTwoVolumeCorollary)
    {n : ℕ} (hn : 2 ≤ n) {E : Set (Space n)} (hE : HasFinitePerimeter E) (hvol : volume E = 1) :
    (1 / (64 * (n : ℝ))) * alpha n E ^ 2 ≤ deficit E := by
  apply deficit_ge_of_uniform_smallRadiusGap (by omega) _ hE hvol
  intro G A hA
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hpow : 1 ≤ (1 + r) ^ (n - 2) := one_le_pow₀ (by linarith)
  apply (ENNReal.ofReal_le_ofReal _).trans (h n hn _ (G.measurableSet_realize A).nullMeasurableSet hA r hr')
  apply add_le_add_right
  calc
    _ = r * 1 * alpha n (G.realize A) ^ 2 / (64 * (n : ℝ)) := by ring
    _ ≤ _ := by gcongr

end CubeWulffV2
