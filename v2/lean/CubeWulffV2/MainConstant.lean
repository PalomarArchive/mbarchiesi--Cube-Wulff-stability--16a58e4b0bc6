module

public import CubeWulffV2.Main
public import CubeWulffV2.EntropyConstantMax

@[expose] public section

/-! Equation (6) with the constant `b` of (5). -/

namespace CubeWulffV2

open MeasureTheory

/-- Equation (6): with `b` the constant of (5),
`P_n(E) - n ≥ α² / (2(n+1) + 4b(n-1)) ≥ α² / ((3 + 2b) n)`. -/
theorem mainLowerBound_entropyConstant {n : ℕ} (hn : 2 ≤ n) {E : Set (Space n)}
    (hE : HasFinitePerimeter E) (hvol : volume E = 1) :
    alpha n E ^ 2 / ((3 + 2 * entropyConstant) * (n : ℝ)) ≤
        alpha n E ^ 2 / (2 * ((n : ℝ) + 1) + 4 * entropyConstant * ((n : ℝ) - 1)) ∧
      alpha n E ^ 2 / (2 * ((n : ℝ) + 1) + 4 * entropyConstant * ((n : ℝ) - 1)) ≤ deficit E := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb0 : 0 < entropyConstant := lt_trans (by norm_num) entropyConstant_gt
  have hb1 := entropyConstant_lt_half
  have hden : 0 < 2 * ((n : ℝ) + 1) + 4 * entropyConstant * ((n : ℝ) - 1) := by nlinarith
  constructor
  · apply div_le_div_of_nonneg_left (sq_nonneg _) hden
    nlinarith [mul_nonneg (sub_nonneg.2 hn') (by linarith : (0 : ℝ) ≤ 1 - 2 * entropyConstant)]
  · rw [div_le_iff₀ hden]
    simpa only [mul_comm] using
      mainLowerBoundSharp _ entropyConstantBound_entropyConstant n hn E hE hvol

end CubeWulffV2
