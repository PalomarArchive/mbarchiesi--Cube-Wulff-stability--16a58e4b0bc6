module

public import CubeWulff.ScaledAsymmetry
public import CubeWulff.Target
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-! The final passage needs only an upper recovery bound for an explicit face
quantity.  The existence of recovery sets and their discrete stability estimate
are separate obligations, exposed below as theorem arguments.  Neither strict
BV convergence nor a distributional/face-perimeter equality is assumed. -/

namespace CubeWulff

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

/-- The actual limit argument for a one-sided, unnormalised recovery sequence.
`q k` is intended to be the exposed-face perimeter.  The discrete inequality and
upper recovery bound are explicit hypotheses, not asserted geometric facts. -/
theorem lowerBound_of_oneSidedRecovery {n : ℕ} (hn : 2 ≤ n)
    {E : Set (Space n)} (hE : volume E = 1)
    (F : ℕ → Set (Space n)) (r q ε : ℕ → ℝ)
    (hF : ∀ k, volume (F k) ≠ ⊤) (hr : ∀ k, 0 ≤ r k)
    (hlim : Tendsto r atTop (𝓝 1))
    (hsd : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (hupper : ∀ k, q k ≤ perimeter E + ε k)
    (hdiscrete : ∀ k, cubeMismatch n (F k) (r k) ^ 2 ≤
      72 * (n : ℝ) * r k ^ (n + 1) * (q k - (n : ℝ) * r k ^ (n - 1))) :
    (1 / (72 * (n : ℝ))) * alpha n E ^ 2 ≤ deficit E := by
  have hα := cubeMismatch_tendsto hE F r hF hr hlim hsd
  have hbound : ∀ k, cubeMismatch n (F k) (r k) ^ 2 ≤
      72 * (n : ℝ) * r k ^ (n + 1) *
        (perimeter E + ε k - (n : ℝ) * r k ^ (n - 1)) := by
    intro k
    have hrk := hr k
    exact (hdiscrete k).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hupper k) _) (by positivity))
  have hright : Tendsto (fun k => 72 * (n : ℝ) * r k ^ (n + 1) *
      (perimeter E + ε k - (n : ℝ) * r k ^ (n - 1))) atTop
      (𝓝 (72 * (n : ℝ) * deficit E)) := by
    have hh := ((hlim.pow (n + 1)).const_mul (72 * (n : ℝ))).mul
      ((hε.const_add (perimeter E)).sub ((hlim.pow (n - 1)).const_mul (n : ℝ)))
    simpa [deficit] using hh
  have hfinal := le_of_tendsto_of_tendsto (hα.pow 2) hright
    (Eventually.of_forall hbound)
  have hpos : 0 < 72 * (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hpos]
  simpa only [mul_comm (deficit E)] using hfinal

end CubeWulff
