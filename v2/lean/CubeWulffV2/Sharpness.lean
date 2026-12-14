module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The analytic obstruction from bipartite box deformations

This file proves the analytic limit calculation for `(p, q)` box deformations
in dimension `n = p + q` (covering both `p = q = n/2` for even `n` and
`p = k, q = k + 1` for odd `n = 2k + 1`). The geometric realization and the
unconditional sharpness assertion are proved in `GeometricSharpness.lean`.
-/

namespace CubeWulffV2

open Filter
open scoped Topology

/-- Perimeter deficit formula for a unit-volume `(p, q)` box with `p` sides of
length `exp (q * ε)` and `q` sides of length `exp (-p * ε)`. -/
noncomputable def bipartiteBoxDeficitPos (p q : ℕ) (ε : ℝ) : ℝ :=
  (p : ℝ) * Real.exp (-((q : ℝ) * ε)) +
    (q : ℝ) * Real.exp ((p : ℝ) * ε) - ((p : ℝ) + (q : ℝ))

/-- Perimeter deficit formula for the dual unit-volume `(p, q)` box with `p`
sides of length `exp (-q * ε)` and `q` sides of length `exp (p * ε)`. -/
noncomputable def bipartiteBoxDeficitNeg (p q : ℕ) (ε : ℝ) : ℝ :=
  (p : ℝ) * Real.exp ((q : ℝ) * ε) +
    (q : ℝ) * Real.exp (-((p : ℝ) * ε)) - ((p : ℝ) + (q : ℝ))

/-- Symmetrized perimeter deficit bound for the `(p, q)` box pair; see
`GeometricSharpness.deficit_bipartiteBoxPos_le` and
`GeometricSharpness.deficit_bipartiteBoxNeg_le`. -/
noncomputable def bipartiteBoxDeficit (p q : ℕ) (ε : ℝ) : ℝ :=
  (p : ℝ) * (Real.cosh ((q : ℝ) * ε) - 1) +
    (q : ℝ) * (Real.cosh ((p : ℝ) * ε) - 1)

/-- Fraenkel asymmetry formula for unit-volume `(p, q)` boxes; see
`GeometricSharpness.alpha_bipartiteBoxPos` and
`GeometricSharpness.alpha_bipartiteBoxNeg`. -/
noncomputable def bipartiteBoxAsymmetry (p q : ℕ) (ε : ℝ) : ℝ :=
  2 * (1 - Real.exp (-((p : ℝ) * (q : ℝ)) * ε))

theorem bipartiteBoxDeficit_eq_avg (p q : ℕ) (ε : ℝ) :
    (bipartiteBoxDeficitPos p q ε + bipartiteBoxDeficitNeg p q ε) / 2 =
      bipartiteBoxDeficit p q ε := by
  unfold bipartiteBoxDeficitPos bipartiteBoxDeficitNeg bipartiteBoxDeficit
  rw [Real.cosh_eq, Real.cosh_eq]
  ring

private theorem hasDerivAt_exp_mul (a : ℝ) :
    HasDerivAt (fun ε : ℝ => Real.exp (a * ε)) a 0 := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (x := a * 0)).comp 0
    ((hasDerivAt_id (0 : ℝ)).const_mul a)

/-- Right-hand exponential slope at zero. -/
theorem exp_slope_right (a : ℝ) :
    Tendsto (fun ε : ℝ => (Real.exp (a * ε) - 1) / ε)
      (𝓝[>] 0) (𝓝 a) := by
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (hasDerivAt_exp_mul a).tendsto_slope_zero_right

private theorem bipartite_asymmetry_tendsto (p q : ℕ) :
    Tendsto (fun ε : ℝ => bipartiteBoxAsymmetry p q ε / ε)
      (𝓝[>] 0) (𝓝 (2 * (p : ℝ) * (q : ℝ))) := by
  have h := exp_slope_right (-((p : ℝ) * (q : ℝ)))
  have h' := h.const_mul (-2 : ℝ)
  convert h' using 1
  · ext ε
    simp only [bipartiteBoxAsymmetry]
    ring
  · congr 1
    ring

/-- Second-order expansion of the scaled hyperbolic cosine at zero. -/
theorem cosh_scaled_tendsto (a : ℝ) :
    Tendsto (fun ε : ℝ => (Real.cosh (a * ε) - 1) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
  have hs := exp_slope_right a
  have he : Tendsto (fun ε : ℝ => Real.exp (a * ε))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    simpa using (hasDerivAt_exp_mul a).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hq := (hs.pow 2).div (tendsto_const_nhds.mul he)
    (by norm_num : (2 : ℝ) * 1 ≠ 0)
  convert hq using 1
  · ext ε
    by_cases hε : ε = 0
    · subst ε
      simp
    · have hExp : Real.exp (a * ε) ≠ 0 := Real.exp_ne_zero (a * ε)
      simp only [Real.cosh_eq, Real.exp_neg, Pi.div_apply]
      field_simp [hε, hExp]
      ring
  · congr 1
    ring

private theorem bipartite_deficit_tendsto (p q : ℕ) :
    Tendsto (fun ε : ℝ => bipartiteBoxDeficit p q ε / ε ^ 2)
      (𝓝[>] 0)
      (𝓝 (((p : ℝ) * (q : ℝ) ^ 2 + (q : ℝ) * (p : ℝ) ^ 2) / 2)) := by
  have h1 := (cosh_scaled_tendsto (q : ℝ)).const_mul (p : ℝ)
  have h2 := (cosh_scaled_tendsto (p : ℝ)).const_mul (q : ℝ)
  have hsum := h1.add h2
  convert hsum using 1
  · ext ε
    simp only [bipartiteBoxDeficit]
    ring
  · congr 1
    ring

/-- Any coefficient valid for every `(p, q)` box parameter is at most
`(p + q) / (8 p q)`. This is the analytic sharpness bound of Theorem 1. -/
theorem bipartite_box_coefficient_le (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      c * bipartiteBoxAsymmetry p q ε ^ 2 ≤ bipartiteBoxDeficit p q ε) :
    c ≤ ((p : ℝ) + (q : ℝ)) / (8 * (p : ℝ) * (q : ℝ)) := by
  have hnorm (ε : ℝ) (hε : 0 < ε) :
      c * (bipartiteBoxAsymmetry p q ε / ε) ^ 2 ≤
        bipartiteBoxDeficit p q ε / ε ^ 2 := by
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hh := div_le_div_of_nonneg_right (h ε hε) hε2
    convert hh using 1; ring
  have ha := bipartite_asymmetry_tendsto p q
  have hd := bipartite_deficit_tendsto p q
  have hleft : Tendsto
      (fun ε : ℝ => c * (bipartiteBoxAsymmetry p q ε / ε) ^ 2)
      (𝓝[>] 0) (𝓝 (c * (2 * (p : ℝ) * (q : ℝ)) ^ 2)) :=
    tendsto_const_nhds.mul (ha.pow 2)
  have hlimit : c * (2 * (p : ℝ) * (q : ℝ)) ^ 2 ≤
      ((p : ℝ) * (q : ℝ) ^ 2 + (q : ℝ) * (p : ℝ) ^ 2) / 2 :=
    le_of_tendsto_of_tendsto hleft hd (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hnorm ε hε)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpq : 0 < (p : ℝ) * (q : ℝ) := mul_pos hpR hqR
  have hc : c * (8 * (p : ℝ) * (q : ℝ)) ≤ (p : ℝ) + (q : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hpq).mp
    calc
      c * (8 * (p : ℝ) * (q : ℝ)) * ((p : ℝ) * (q : ℝ)) =
          2 * (c * (2 * (p : ℝ) * (q : ℝ)) ^ 2) := by ring
      _ ≤ 2 * (((p : ℝ) * (q : ℝ) ^ 2 + (q : ℝ) * (p : ℝ) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hlimit (by norm_num)
      _ = ((p : ℝ) + (q : ℝ)) * ((p : ℝ) * (q : ℝ)) := by ring
  exact (le_div_iff₀ (by positivity : 0 < 8 * (p : ℝ) * (q : ℝ))).2 hc

end CubeWulffV2
