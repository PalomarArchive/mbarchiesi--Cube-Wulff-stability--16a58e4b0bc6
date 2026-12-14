module

public import CubeWulff.Scalar
public import CubeWulff.Algebra

@[expose] public section

/-!
# The complete numerical prism step

`prismNumericalDeficit` is the right hand side of the paper's prism-deficit
identity. The theorems below do not assert that an actual set has this
perimeter or satisfies the required asymmetry comparison. Those are geometric
inputs. Their concrete proofs are supplied by `PrismGeometry.lean` and
`GridPrismStability.lean`.
-/

namespace CubeWulff

noncomputable def prismNumericalDeficit (m : ℕ) (p d : ℝ) : ℝ :=
  d / p ^ ((1 : ℝ) / (m : ℝ)) + g m p

theorem beta_nonneg {p : ℝ} (hp : 0 < p) : 0 ≤ beta p := by
  have hmin : min p p⁻¹ ≤ 1 := by
    by_cases h : p ≤ 1
    · exact (min_le_left _ _).trans h
    · have hi : p⁻¹ ≤ 1 := (inv_le_one₀ hp).2 (le_of_lt (lt_of_not_ge h))
      exact (min_le_right _ _).trans hi
  unfold beta
  linarith

/-- All scalar branches of the prism lemma, for an arbitrary base constant `K`. -/
theorem prism_numerical_bound {m : ℕ} (hm : 1 ≤ m)
    {p d a α K : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hα₂ : α ≤ 2) (hK : 0 < K)
    (hbase : a ^ 2 ≤ K * d) (htriangle : α ≤ a + beta p)
    (hmargin : 1 / 2 ≤ p → p ≤ 2 →
      K * p ^ ((1 : ℝ) / (m : ℝ)) + 8 ≤ 72 * ((m : ℝ) + 1)) :
    α ^ 2 ≤ 72 * ((m : ℝ) + 1) * prismNumericalDeficit m p d := by
  have hr : 0 < p ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hp _
  have hg := g_nonneg hm hp
  by_cases h : 1 / 2 ≤ p ∧ p ≤ 2
  · exact prism_transfer ha (beta_nonneg hp) hα hK hr hd hg hbase
      (beta_sq_le_g hm hp) htriangle (hmargin h.1 h.2)
  · have hout : p ≤ 1 / 2 ∨ 2 ≤ p := by
      by_cases hleft : p ≤ 1 / 2
      · exact Or.inl hleft
      · exact Or.inr (by by_contra hright; exact h ⟨by linarith, by linarith⟩)
    have hgc := g_outside hm hp hout
    have hD : c₀ ≤ prismNumericalDeficit m p d := by
      unfold prismNumericalDeficit
      have hdiv : 0 ≤ d / p ^ ((1 : ℝ) / (m : ℝ)) := div_nonneg hd (le_of_lt hr)
      linarith
    have hC : 0 ≤ 72 * ((m : ℝ) + 1) := by positivity
    have hnum : 4 ≤ (72 * ((m : ℝ) + 1)) * c₀ := by
      have hc := mul_le_mul_of_nonneg_left c₀_lower hC
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    exact large_deficit_bound hα hα₂ hD hC hnum

end CubeWulff
