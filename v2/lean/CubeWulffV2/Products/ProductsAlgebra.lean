module

public import CubeWulffV2.Products.Basics

@[expose] public section

/-! The scalar conclusion of Step 1 of the proof of Theorem 3, equations (57)–(58). -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

/-- From `(γ/2) A ≤ m J + Λ_d √(m (D′ - J) / d)` with `0 ≤ J ≤ D′ ≤ D` to
`c_d A² / N² ≤ D / N`. -/
theorem products_algebra {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {A D D₁ J : ℝ}
    (hA0 : 0 ≤ A) (hA2 : A ≤ 2) (hJ : 0 ≤ J) (hJD : J ≤ D₁) (hDD : D₁ ≤ D)
    (h : tiltConstant / 2 * A ≤ m * J + fitConstant d * Real.sqrt (m * (D₁ - J) / d)) :
    productConstant d / ((d : ℝ) * m) ^ 2 * A ^ 2 ≤ D / ((d : ℝ) * m) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : 0 ≤ D := by linarith
  set q : ℝ := (m : ℝ) * D
  have hq0 : 0 ≤ q := mul_nonneg hm_pos.le hD0
  set κ : ℝ := 1 + fitConstant d / Real.sqrt d
  have hΛ : 1 ≤ fitConstant d := one_le_fitConstant d
  have hκ1 : 1 ≤ κ := by
    have : 0 ≤ fitConstant d / Real.sqrt d := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hγ0 : 0 < tiltConstant := tiltConstant_pos
  have hγ1 : tiltConstant < 1 := tiltConstant_lt_one
  have hkey : tiltConstant ^ 2 * A ^ 2 ≤ 4 * κ ^ 2 * q := by
    rcases le_total q 1 with hq1 | hq1
    · set s : ℝ := Real.sqrt q
      have hs0 : 0 ≤ s := Real.sqrt_nonneg q
      have hs2 : s ^ 2 = q := Real.sq_sqrt hq0
      have hs1 : s ≤ 1 := by nlinarith
      have hqs : q ≤ s := by nlinarith
      have hdiv : (m : ℝ) * (D₁ - J) / d ≤ q / d := by
        apply div_le_div_of_nonneg_right _ hd_pos.le
        nlinarith
      have hsqrt : Real.sqrt ((m : ℝ) * (D₁ - J) / d) ≤ s / Real.sqrt d := by
        calc Real.sqrt ((m : ℝ) * (D₁ - J) / d) ≤ Real.sqrt (q / d) := Real.sqrt_le_sqrt hdiv
          _ = s / Real.sqrt d := Real.sqrt_div hq0 d
      have hmJ : (m : ℝ) * J ≤ q := by nlinarith
      have h1 : tiltConstant / 2 * A ≤ q + fitConstant d * (s / Real.sqrt d) := by
        nlinarith
      have h2 : fitConstant d * (s / Real.sqrt d) = (fitConstant d / Real.sqrt d) * s := by
        ring
      have h3 : tiltConstant * A ≤ 2 * (κ * s) := by
        have : κ * s = s + (fitConstant d / Real.sqrt d) * s := by ring
        linarith
      have h4 : 0 ≤ tiltConstant * A := mul_nonneg hγ0.le hA0
      nlinarith
    · have h1 : 0 ≤ tiltConstant * A := mul_nonneg hγ0.le hA0
      have h2 : tiltConstant * A ≤ 2 * κ := by nlinarith
      have h3 : tiltConstant ^ 2 * A ^ 2 ≤ 4 * κ ^ 2 := by nlinarith
      have h4 : 0 ≤ 4 * κ ^ 2 := by positivity
      nlinarith
  calc productConstant d / ((d : ℝ) * m) ^ 2 * A ^ 2
      = (d : ℝ) * (tiltConstant ^ 2 * A ^ 2) / (4 * κ ^ 2 * ((d : ℝ) * m) ^ 2) := by
        have hPC : productConstant d = d * tiltConstant ^ 2 / (4 * κ ^ 2) := rfl
        have hκ_ne : κ ≠ 0 := by linarith
        rw [hPC]
        field_simp
    _ ≤ (d : ℝ) * (4 * κ ^ 2 * q) / (4 * κ ^ 2 * ((d : ℝ) * m) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hd_pos.le) (by positivity)
    _ = D / ((d : ℝ) * m) := by
        have hκ_ne : κ ≠ 0 := by linarith
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        dsimp [q]
        field_simp

end CubeWulffV2
