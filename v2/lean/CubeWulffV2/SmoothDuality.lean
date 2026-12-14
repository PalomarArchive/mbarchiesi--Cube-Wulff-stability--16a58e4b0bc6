module

public import CubeWulffV2.RecoveryAnalytic
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

@[expose] public section

/-!
Smooth approximation tools for the L¹ duality step. The approximation
below preserves compact support by convolving two compactly supported maps.
-/

namespace CubeWulffV2


open MeasureTheory Function Metric
open scoped Convolution

/-- A continuous compactly supported scalar function on `Space n` has
uniformly close smooth compactly supported approximants. -/
theorem exists_smooth_compact_uniform_approx {n : ℕ}
    {f : Space n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Space n → ℝ,
      ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ ∀ x, |g x - f x| < ε := by
  have hfu : UniformContinuous f :=
    hf.uniformContinuous_of_tendsto_cocompact hfc.is_zero_at_infty
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp hfu (ε / 2) (half_pos hε)
  let φ : ContDiffBump (0 : Space n) :=
    ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g : Space n → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  refine ⟨g, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hf.locallyIntegrable
  · exact φ.hasCompactSupport_normed.convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hfc
  · intro x
    have hh : dist (g x) (f x) ≤ ε / 2 :=
      φ.dist_normed_convolution_le (μ := volume) (x₀ := x)
        hf.aestronglyMeasurable (fun y hy => (hclose hy).le)
    simpa only [Real.dist_eq, abs_sub_comm] using hh.trans_lt (half_lt_self hε)


end CubeWulffV2
