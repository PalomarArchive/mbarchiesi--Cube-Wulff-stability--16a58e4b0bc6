module

public import CubeWulffV2.ScaledAsymmetry
public import CubeWulffV2.Target
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-! Convergence of the cube mismatch along sequences converging in
symmetric-difference volume with radii tending to one. -/

namespace CubeWulffV2

open MeasureTheory Filter
open scoped Topology symmDiff

theorem cubeMismatch_tendsto {n : ℕ} {E : Set (Space n)} (hE : volume E = 1)
    (F : ℕ → Set (Space n)) (r : ℕ → ℝ)
    (hF : ∀ k, volume (F k) ≠ ⊤) (hr : ∀ k, 0 ≤ r k)
    (hlim : Tendsto r atTop (𝓝 1))
    (hsd : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k => cubeMismatch n (F k) (r k)) atTop (𝓝 (alpha n E)) := by
  have herr : Tendsto (fun k => |r k ^ n - 1|) atTop (𝓝 0) := by
    simpa using ((hlim.pow n).sub_const 1).abs
  have hupper : Tendsto (fun k => (volume (F k ∆ E)).toReal + |r k ^ n - 1|)
      atTop (𝓝 0) := by simpa using hsd.add herr
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun k =>
    cubeMismatch_alpha_bound n hE (hF k) (hr k)) hupper

end CubeWulffV2
