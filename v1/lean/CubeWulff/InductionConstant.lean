module

public import CubeWulff.Scalar

@[expose] public section

namespace CubeWulff

/-- The four constraints used by the induction in Proposition 1 are simultaneously
satisfied in every dimension precisely when the induction constant is at least 72.
The gluing constraint in dimension two gives necessity. -/
theorem induction_constant_constraints_iff (C : ℝ) :
    (∀ n : ℕ, 2 ≤ n →
      8 ≤ C * (3 - 2 * Real.sqrt 2) ∧ 16 ≤ 2 * C ∧
      144 ≤ C * n ∧ 4 ≤ C * n * c₀) ↔ 72 ≤ C := by
  constructor
  · intro h
    have htwo := (h 2 (by decide)).2.2.1
    norm_num at htwo
    linarith
  · intro hC n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hCn := mul_le_mul hC hn' (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ C)
    have hm := mul_le_mul hC margin_numeric.le (by norm_num : (0 : ℝ) ≤ 17 / 100)
      (by linarith : 0 ≤ C)
    have hlast := mul_le_mul hCn c₀_lower (by norm_num : (0 : ℝ) ≤ 1 / 6)
      (by linarith : 0 ≤ C * n)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end CubeWulff
