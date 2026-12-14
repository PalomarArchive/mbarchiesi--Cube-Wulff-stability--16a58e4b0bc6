module

public import CubeWulffV2.Target
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-! The scalar constant `b` of equation (5): an explicit admissible value below `1/2`. -/

namespace CubeWulffV2

open Real Finset

/-- The uniform bound `(1 - e^{-t})² ≤ (12/25) t`, which gives `b ≤ 12/25 < 1/2`. -/
theorem entropyConstantBound_twelve_twentyFifths : EntropyConstantBound (12 / 25) := by
  intro t ht
  set u := 1 - exp (-t) with hu
  have hu0 : 0 < u := by
    have := Real.exp_lt_exp.2 (show -t < 0 by linarith)
    rw [exp_zero] at this
    linarith
  have hu1 : u < 1 := by have := exp_pos (-t); linarith
  have hab : |u| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hS := Real.hasSum_pow_div_log_of_abs_lt_one hab
  have h1u : 1 - u = exp (-t) := by rw [hu]; ring
  rw [h1u, log_exp, neg_neg] at hS
  have hle := sum_le_hasSum (range 4) (fun i _ => by positivity) hS
  simp [Finset.sum_range_succ] at hle
  nlinarith [hle, mul_pos hu0 hu0, mul_pos (mul_pos hu0 hu0) hu0,
    mul_nonneg (sub_nonneg.2 hu1.le) hu0.le]

end CubeWulffV2
