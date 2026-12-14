module

public import CubeWulffV2.SmoothDuality

@[expose] public section

/-! Uniform approximation by actual admissible perimeter tests. -/

namespace CubeWulffV2

private theorem normalizedReal_bounds {a b δ : ℝ} (hδ : 0 < δ)
    (hb : |b| ≤ 1) (hab : |a - b| < δ) :
    |a / (1 + δ)| ≤ 1 ∧ |a / (1 + δ) - b| < 2 * δ := by
  have hd : 0 < 1 + δ := by linarith
  have ha : |a| ≤ 1 + δ := by
    have htri : |a| ≤ |a - b| + |b| := by
      calc
        |a| = |(a - b) + b| := by congr 1; ring
        _ ≤ |a - b| + |b| := abs_add_le _ _
    linarith
  have hfirst : |a / (1 + δ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by simpa only [one_mul] using ha)
  have hnum : |(a - b) - δ * b| < 2 * δ := by
    have htri : |(a - b) - δ * b| ≤ |a - b| + |δ * b| := by
      simpa only [abs_zero, sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (a - b) 0 (δ * b))
    rw [abs_mul, abs_of_pos hδ] at htri
    have hmul : δ * |b| ≤ δ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hδ.le
    linarith
  have heq : a / (1 + δ) - b = ((a - b) - δ * b) / (1 + δ) := by
    field_simp
    ring
  constructor
  · exact hfirst
  · rw [heq, abs_div, abs_of_pos hd]
    apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_nonneg hδ.le hδ.le]

/-- A continuous compactly supported function bounded by one is uniformly
approximated by members of the perimeter test class. -/
theorem exists_perimeterTest_uniform_approx {n : ℕ}
    {f : Space n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfbound : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : PerimeterTest n, ∀ x, |φ.val x - f x| < ε := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨g, hgcd, hgc, hgclose⟩ :=
    exists_smooth_compact_uniform_approx hf hfc hδ
  let c : ℝ := (1 + δ)⁻¹
  have hcbound : ∀ x, |c * g x| ≤ 1 := by
    intro x
    have h := (normalizedReal_bounds hδ (hfbound x) (hgclose x)).1
    change |(1 + δ)⁻¹ * g x| ≤ 1
    simpa only [inv_mul_eq_div] using h
  have hcd : ContDiff ℝ 1 (fun x : Space n => c * g x) :=
    contDiff_const.mul hgcd
  have hcompact : HasCompactSupport (fun x : Space n => c * g x) := by
    have hm : HasCompactSupport ((fun _ : Space n => c) * g) := hgc.mul_left
    simpa only [Pi.mul_def] using hm
  let φ : PerimeterTest n := ⟨fun x => c * g x, hcd, hcompact, hcbound⟩
  refine ⟨φ, ?_⟩
  intro x
  have h := (normalizedReal_bounds hδ (hfbound x) (hgclose x)).2
  have hεeq : 2 * δ = ε := by dsimp [δ]; ring
  change |c * g x - f x| < ε
  change |(1 + δ)⁻¹ * g x - f x| < ε
  rw [inv_mul_eq_div, ← hεeq]
  exact h

end CubeWulffV2
