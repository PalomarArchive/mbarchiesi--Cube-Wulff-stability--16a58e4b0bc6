module

public import CubeWulffV2.BoundedApproximation
public import CubeWulffV2.SmoothTestApprox

@[expose] public section

/-! Smooth-test norm duality for sign-valued integrable functions. This is
the exact class needed for differences of indicator functions. -/

namespace CubeWulffV2

open MeasureTheory

theorem integrable_mul_unit_bounded {n : ℕ} {f g : Space n → ℝ}
    (hf : Integrable f volume) (hg : AEStronglyMeasurable g volume)
    (hgb : ∀ x, |g x| ≤ 1) : Integrable (fun x => f x * g x) volume := by
  exact hf.mul_bdd hg (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hgb x)

/-- A uniform bound tested on the perimeter test class also holds for
continuous compactly supported functions bounded by one. -/
theorem continuous_test_bound_of_smooth {n : ℕ} {f : Space n → ℝ}
    (hf : Integrable f volume) {C : ℝ}
    (htest : ∀ φ : PerimeterTest n, |∫ x, f x * φ.val x| ≤ C)
    {g : Space n → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgb : ∀ x, |g x| ≤ 1) : (∫ x, f x * g x) ≤ C := by
  let M : ℝ := ∫ x, |f x|
  have hM : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  have hfg := integrable_mul_unit_bounded hf hg.aestronglyMeasurable hgb
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨φ, hφ⟩ := exists_perimeterTest_uniform_approx hg hgc hgb hδ
  have hfφ := integrable_mul_unit_bounded hf φ.property.1.continuous.aestronglyMeasurable
    φ.property.2.2
  have hpoint : ∀ x, |f x * g x - f x * φ.val x| ≤ δ * |f x| := by
    intro x
    rw [← mul_sub, abs_mul, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hφ x).le (abs_nonneg _)
  have herr : |(∫ x, f x * g x) - ∫ x, f x * φ.val x| ≤ δ * M := by
    rw [← integral_sub hfg hfφ]
    calc
      |∫ x, f x * g x - f x * φ.val x| ≤
          ∫ x, |f x * g x - f x * φ.val x| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x => f x * g x - f x * φ.val x)
      _ ≤ ∫ x, δ * |f x| :=
        integral_mono (hfg.sub hfφ).abs (hf.abs.const_mul δ) hpoint
      _ = δ * M := integral_const_mul _ _
  have hδε : δ * M ≤ ε := by
    have heq : δ * (M + 1) = ε := by
      dsimp [δ]
      exact div_mul_cancel₀ ε (by linarith)
    nlinarith
  have hbound := htest φ
  have hdiff := le_abs_self ((∫ x, f x * g x) - ∫ x, f x * φ.val x)
  have hval := le_abs_self (∫ x, f x * φ.val x)
  linarith

/-- For `{-1,0,1}`-valued integrable functions, smooth compact tests recover
the full L¹ norm. The identity `f²=|f|` encodes the sign-valued hypothesis. -/
theorem sign_norm_le_of_smooth_test_bound {n : ℕ} {f : Space n → ℝ}
    (hf : Integrable f volume) (hfb : ∀ x, |f x| ≤ 1)
    (hfsq : ∀ x, f x ^ 2 = |f x|) {C : ℝ}
    (htest : ∀ φ : PerimeterTest n, |∫ x, f x * φ.val x| ≤ C) :
    (∫ x, |f x|) ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, hg, hgc, hgb, hgi, herr⟩ :=
    exists_bounded_compact_L1_approx hf hfb hε
  have hfg := integrable_mul_unit_bounded hf hg.aestronglyMeasurable hgb
  have htestg := continuous_test_bound_of_smooth hf htest hg hgc hgb
  have hpoint : ∀ x, |f x| - f x * g x ≤ |f x - g x| := by
    intro x
    calc
      |f x| - f x * g x = f x * (f x - g x) := by rw [← hfsq x]; ring
      _ ≤ |f x * (f x - g x)| := le_abs_self _
      _ = |f x| * |f x - g x| := abs_mul _ _
      _ ≤ |f x - g x| := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hfb x) (abs_nonneg (f x - g x))
  have hi := integral_mono (hf.abs.sub hfg) (hf.sub hgi).abs hpoint
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hf.abs hfg] at hi
  linarith

end CubeWulffV2
