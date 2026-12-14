module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

/-! Right-hand slope estimates from lower bounds on interval increments. -/

namespace CubeWulffV2.CoareaSlope

open Filter Set
open scoped ENNReal Topology

/-- A lower bound on right-hand difference quotients passes to the derivative. -/
theorem le_deriv_of_eventually_mul_le_increments {V : ℝ → ℝ} {x b d : ℝ}
    (hderiv : HasDerivAt V d x)
    (hbound : ∀ᶠ v in 𝓝[>] x, b * (v - x) ≤ V v - V x) :
    b ≤ d := by
  apply ge_of_tendsto (hderiv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [self_mem_nhdsWithin, hbound] with v hv hmul
  rw [slope_def_field]
  exact (le_div_iff₀ (sub_pos.mpr (mem_Ioi.mp hv))).2 hmul

/-- Right lower semicontinuity and lower estimates on interval increments bound
the value at the left endpoint by the derivative. -/
theorem le_ofReal_deriv_of_lowerBounds {p : ℝ → ℝ≥0∞} {V : ℝ → ℝ} {x d : ℝ}
    (hderiv : HasDerivAt V d x)
    (hlsc : ∀ b : ℝ, 0 ≤ b → ENNReal.ofReal b < p x →
      ∀ᶠ y in 𝓝[>] x, ENNReal.ofReal b ≤ p y)
    (hinc : ∀ b : ℝ, 0 ≤ b → ∀ᶠ v in 𝓝[>] x,
      (∀ y ∈ Ioo x v, ENNReal.ofReal b ≤ p y) → b * (v - x) ≤ V v - V x) :
    p x ≤ ENNReal.ofReal d := by
  by_contra! hgap
  obtain ⟨c, hdc, hcp⟩ := exists_between hgap
  have hc : c ≠ ⊤ := hcp.ne_top
  let b := c.toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hbc : ENNReal.ofReal b = c := ENNReal.ofReal_toReal hc
  obtain ⟨u, hxu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlsc b hb (hbc ▸ hcp))
  have hbd : b ≤ d := le_deriv_of_eventually_mul_le_increments hderiv (by
    filter_upwards [Ioo_mem_nhdsGT hxu, hinc b hb] with v hv hstep
    exact hstep fun y hy => hu ⟨hy.1, hy.2.trans hv.2⟩)
  exact hdc.not_ge (hbc ▸ ENNReal.ofReal_le_ofReal hbd)

end CubeWulffV2.CoareaSlope
