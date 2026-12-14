module

public import CubeWulffV2.GridReduction
public import CubeWulffV2.GridScaling
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Converting finite-grid approximation estimates into the exact recovery
sequence used in the limiting theorem. -/

namespace CubeWulffV2
open MeasureTheory Filter
open scoped Topology symmDiff

/-- Arbitrarily accurate finite-grid approximation, with an upper face bound,
yields a positive-volume recovery sequence with its own volume radius.
The analytic approximation statement is the explicit input to this constructor. -/
theorem gridRecovery_of_approximations {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} (hE : NullMeasurableSet E volume) (hvol : volume E = 1)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (G : RectangularGrid n) (A : Finset G.Index),
      0 < (volume (G.realize A)).toReal ∧
      (volume (G.realize A ∆ E)).toReal ≤ ε ∧
      G.facePerimeter A ≤ perimeter E + ε) : Nonempty (GridRecovery n E) := by
  classical
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := by intro k; dsimp [ε]; positivity
  choose G A hpos hdist hface using (fun k => happrox (ε k) (hε k))
  let v : ℕ → ℝ := fun k => (volume ((G k).realize (A k))).toReal
  let r : ℕ → ℝ := fun k => (v k) ^ (n : ℝ)⁻¹
  have hlimε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdistlim : Tendsto (fun k => (volume ((G k).realize (A k) ∆ E)).toReal)
      atTop (𝓝 0) := squeeze_zero (fun _ => ENNReal.toReal_nonneg) hdist hlimε
  have hvdist (k : ℕ) : |v k - 1| ≤
      (volume ((G k).realize (A k) ∆ E)).toReal := by
    have h := abs_measureReal_sub_le_measureReal_symmDiff'
      ((G k).measurableSet_realize (A k)).nullMeasurableSet hE
      ((G k).volume_realize_ne_top (A k)) (by rw [hvol]; norm_num)
    simpa only [Measure.real, hvol, ENNReal.toReal_one] using h
  have hvlim : Tendsto v atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) hvdist hdistlim
  have hrlim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using hvlim.rpow_const (p := (n : ℝ)⁻¹) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  have hrpos (k : ℕ) : 0 < r k := Real.rpow_pos_of_pos (hpos k) _
  have hrpow (k : ℕ) : r k ^ n = v k := by
    exact Real.rpow_inv_natCast_pow (hpos k).le (Nat.ne_of_gt hn)
  refine ⟨{
    grid := G
    occupied := A
    radius := r
    radius_pos := hrpos
    volume_eq := ?_
    radius_tendsto := hrlim
    symmetricDifference := hdistlim
    error := ε
    error_tendsto := hlimε
    face_bound := hface
  }⟩
  intro k
  rw [← ENNReal.ofReal_pow (hrpos k).le, hrpow]
  exact (ENNReal.ofReal_toReal ((G k).volume_realize_ne_top (A k))).symm

end CubeWulffV2
