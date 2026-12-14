module

public import CubeWulffV2.BoxStability
public import CubeWulffV2.EntropyConstant
public import CubeWulffV2.StrictApproximation
public import CubeWulffV2.GeometricSharpness

@[expose] public section

/-! Theorem 1 and Proposition 1: from finite unions of boxes to arbitrary sets
of finite perimeter, by the strict approximation of Lemma 4. -/

namespace CubeWulffV2

open MeasureTheory Filter
open scoped Topology ENNReal symmDiff

/-- Both inequalities of Proposition 2 pass to every unit-volume set of finite
perimeter along the approximating sequence of Lemma 4. -/
theorem entropy_stability {n : ℕ} (hn : 2 ≤ n) {E : Set (Space n)}
    (hE : HasFinitePerimeter E) (hvol : volume E = 1)
    {b : ℝ} (hb : EntropyConstantBound b) :
    alpha n E ^ 2 ≤ (2 * ((n : ℝ) + 1) + 4 * b * ((n : ℝ) - 1)) * deficit E ∧
      alpha n E ≤ Real.sqrt (2 * (n : ℝ) * deficit E) + 2 * (n : ℝ) * deficit E := by
  obtain ⟨F, hF, hdist, hP, hV⟩ := lemmaSix (by omega : 0 < n) hE (by simp [hvol])
  have hFvol := hV hvol
  have hFk (j : ℕ) := (hF j).1.isFiniteBoxUnion.entropy_stability hn (hFvol j) hb
  have hdist' : Tendsto (fun j => (volume (F j ∆ E)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hdist
  have hα : Tendsto (fun j => alpha n (F j)) atTop (𝓝 (alpha n E)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using squeeze_zero (fun j => abs_nonneg (alpha n (F j) - alpha n E))
      (fun j => alpha_lipschitz n (hFvol j) hvol) hdist'
  have hD : Tendsto (fun j => deficit (F j)) atTop (𝓝 (deficit E)) := hP.sub_const _
  constructor
  · exact le_of_tendsto_of_tendsto' (hα.pow 2) (hD.const_mul _) (fun j => (hFk j).1)
  · have hD2 := hD.const_mul (2 * (n : ℝ))
    exact le_of_tendsto_of_tendsto' hα ((Real.continuous_sqrt.tendsto _).comp hD2 |>.add hD2)
      (fun j => (hFk j).2)

/-- The first inequality of (6), for every admissible constant. -/
theorem mainLowerBoundSharp : MainLowerBoundSharp :=
  fun _ hb _ hn _ hE hvol => (entropy_stability hn hE hvol hb).1

/-- The cube Wulff inequality `Pₙ(E) ≥ n` for unit-volume sets of finite perimeter. -/
theorem deficit_nonneg {n : ℕ} (hn : 2 ≤ n) {E : Set (Space n)}
    (hE : HasFinitePerimeter E) (hvol : volume E = 1) : 0 ≤ deficit E := by
  have h := (entropy_stability hn hE hvol entropyConstantBound_twelve_twentyFifths).1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra hneg
  have : (2 * ((n : ℝ) + 1) + 4 * (12 / 25) * ((n : ℝ) - 1)) * deficit E < 0 :=
    mul_neg_of_pos_of_neg (by nlinarith) (not_le.mp hneg)
  nlinarith [sq_nonneg (alpha n E)]

/-- The lower bound (4) with the coefficient `1/(4n)`. -/
theorem mainLowerBound : MainLowerBound := by
  intro n hn E hE hvol
  have h := (entropy_stability hn hE hvol entropyConstantBound_twelve_twentyFifths).1
  have hD := deficit_nonneg hn hE hvol
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : alpha n E ^ 2 ≤ 4 * (n : ℝ) * deficit E :=
    h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hD)
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith

/-- Proposition 1, in both forms (8) and (9). -/
theorem smallAsymmetry : SmallAsymmetry := by
  intro n hn E hE hvol
  have h := (entropy_stability hn hE hvol entropyConstantBound_twelve_twentyFifths).2
  refine ⟨h, ?_⟩
  have hD := deficit_nonneg hn hE hvol
  have hα := alpha_nonneg n E
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt (2 * (n : ℝ) * deficit E) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 2 * (n : ℝ) * deficit E := Real.sq_sqrt (by positivity)
  rw [← hss] at h
  set q := Real.sqrt (1 + 4 * alpha n E) with hq
  have hq1 : 1 ≤ q := by
    rw [hq]; exact Real.one_le_sqrt.mpr (by linarith)
  have hqq : q ^ 2 = 1 + 4 * alpha n E := Real.sq_sqrt (by linarith)
  -- `2α / (1 + q) = (q - 1) / 2 ≤ s`
  have hfrac : 2 * alpha n E / (1 + q) = (q - 1) / 2 := by
    rw [div_eq_div_iff (by linarith) (by norm_num)]
    nlinarith
  have hle : (q - 1) / 2 ≤ s := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    nlinarith
  rw [hfrac, one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  have : ((q - 1) / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
  linarith

/-- All assertions of Theorem 1. -/
theorem theoremOne : TheoremOne := ⟨mainLowerBound, mainLowerBoundSharp, mainSharpness⟩

end CubeWulffV2
