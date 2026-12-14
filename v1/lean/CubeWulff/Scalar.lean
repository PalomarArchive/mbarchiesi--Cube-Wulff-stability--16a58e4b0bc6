module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Scalar inequalities for the prism deficit in the cube Wulff argument. -/

namespace CubeWulff

noncomputable def g (m : ℕ) (p : ℝ) : ℝ :=
  (m : ℝ) * p ^ (-(1 : ℝ) / (m : ℝ)) + p - (m : ℝ) - 1

noncomputable def beta (p : ℝ) : ℝ := 2 * (1 - min p p⁻¹)

noncomputable def c₀ : ℝ := Real.log 2 - 1 / 2

theorem g_ge_log_deficit {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p) :
    p - 1 - Real.log p ≤ g m p := by
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ) < 1) hm)
  have hm₀ : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hpow : p ^ (-(1 : ℝ) / (m : ℝ)) =
      Real.exp (-Real.log p / (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hp]
    congr 1
    ring
  have hexp := Real.add_one_le_exp (-Real.log p / (m : ℝ))
  have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hmpos)
  have hid : (m : ℝ) * (-Real.log p / (m : ℝ)) = -Real.log p := by
    field_simp [hm₀]
  unfold g
  rw [hpow]
  nlinarith

theorem g_nonneg {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p) :
    0 ≤ g m p := by
  have hlog := Real.log_le_sub_one_of_pos hp
  have hg := g_ge_log_deficit hm hp
  linarith

theorem log_two_upper : Real.log 2 ≤ (3 / 4 : ℝ) := by
  apply (Real.log_le_iff_le_exp (show (0 : ℝ) < 2 by norm_num)).2
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  norm_num at h
  linarith

theorem c₀_lower : (1 / 6 : ℝ) ≤ c₀ := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  unfold c₀
  norm_num at h
  linarith

theorem log_deficit_lower_left {p : ℝ} (hp : 0 < p)
    (hsmall : p ≤ 1 / 2) : c₀ ≤ p - 1 - Real.log p := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 2 * p by positivity)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hp)] at h
  unfold c₀
  linarith

theorem log_deficit_lower_right {p : ℝ} (hlarge : 2 ≤ p) :
    c₀ ≤ p - 1 - Real.log p := by
  have hp : 0 < p := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < p / 2 by positivity)
  rw [Real.log_div (ne_of_gt hp) (by norm_num : (2 : ℝ) ≠ 0)] at h
  have htwo := log_two_upper
  unfold c₀
  linarith

theorem g_outside {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p)
    (hout : p ≤ 1 / 2 ∨ 2 ≤ p) : c₀ ≤ g m p := by
  have hlog : c₀ ≤ p - 1 - Real.log p := by
    rcases hout with h | h
    · exact log_deficit_lower_left hp h
    · exact log_deficit_lower_right h
  exact le_trans hlog (g_ge_log_deficit hm hp)

private theorem log_deficit_ge_left_sq {p : ℝ} (hp : 0 < p) (hle : p ≤ 1) :
    (1 - p) ^ 2 / 2 ≤ p - 1 - Real.log p := by
  have hq : 0 ≤ p⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hp).2 hle)
  have hlog := Real.le_log_one_add_of_nonneg hq
  have hdeneq : (p⁻¹ - 1) + 2 = p⁻¹ + 1 := by ring
  have harg : 1 + (p⁻¹ - 1) = p⁻¹ := by ring
  rw [hdeneq, harg, Real.log_inv] at hlog
  have hden : p⁻¹ + 1 ≠ 0 := ne_of_gt (by positivity)
  have hpden : 1 + p ≠ 0 := ne_of_gt (by linarith)
  have hprod : p * p⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp)
  have hfrac : 2 * (p⁻¹ - 1) / (p⁻¹ + 1) = 2 * (1 - p) / (1 + p) := by
    apply (div_eq_div_iff hden hpden).2
    nlinarith
  rw [hfrac] at hlog
  have hx : 0 ≤ 1 - p := by linarith
  have hx3 : 0 ≤ (1 - p) ^ 3 := pow_nonneg hx _
  have hpoly : ((1 - p) + (1 - p) ^ 2 / 2) * (1 + p) ≤ 2 * (1 - p) := by
    nlinarith
  have hbound : (1 - p) + (1 - p) ^ 2 / 2 ≤ 2 * (1 - p) / (1 + p) :=
    (le_div_iff₀ (by linarith : 0 < 1 + p)).2 hpoly
  linarith

private theorem log_deficit_ge_right_sq {p : ℝ} (hge : 1 ≤ p) :
    (1 - p⁻¹) ^ 2 / 2 ≤ p - 1 - Real.log p := by
  have hp : 0 < p := by linarith
  have hlognonneg : 0 ≤ Real.log p := Real.log_nonneg hge
  have hq := Real.quadratic_le_exp_of_nonneg hlognonneg
  rw [Real.exp_log hp] at hq
  have hloglower := Real.one_sub_inv_le_log_of_pos hp
  have hinvone : p⁻¹ ≤ 1 := (inv_le_one₀ hp).2 hge
  have hsq : (1 - p⁻¹) ^ 2 ≤ (Real.log p) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hloglower)
      (show 0 ≤ Real.log p + (1 - p⁻¹) by linarith)]
  linarith

/-- The sharp global scalar estimate (sharp as `p → 1`). -/
theorem beta_sq_le_log_deficit {p : ℝ} (hp : 0 < p) :
    beta p ^ 2 ≤ 8 * (p - 1 - Real.log p) := by
  rcases le_total p 1 with hle | hge
  · have hmin : min p p⁻¹ = p := by
      apply min_eq_left
      have hs : p ^ 2 ≤ 1 := by nlinarith
      have h : p ≤ (1 : ℝ) / p := (le_div_iff₀ hp).2 (by nlinarith)
      simpa only [one_div] using h
    have hpsi := log_deficit_ge_left_sq hp hle
    rw [beta, hmin]
    nlinarith
  · have hmin : min p p⁻¹ = p⁻¹ := by
      apply min_eq_right
      have hs : 1 ≤ p ^ 2 := by nlinarith
      have h : (1 : ℝ) / p ≤ p := (div_le_iff₀ hp).2 (by nlinarith)
      simpa only [one_div] using h
    have hpsi := log_deficit_ge_right_sq hge
    rw [beta, hmin]
    nlinarith

theorem beta_sq_le_g {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p) :
    beta p ^ 2 ≤ 8 * g m p := by
  have hbeta := beta_sq_le_log_deficit hp
  have hg := g_ge_log_deficit hm hp
  linarith

theorem margin_lower {m : ℕ} (hm : 2 ≤ m) :
    3 - 2 * Real.sqrt 2 ≤
      (m : ℝ) + 1 - (m : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hm)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ht0 : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
  have ht1 : (2 : ℝ) / (m : ℝ) ≤ 1 := (div_le_iff₀ hmpos).2 (by linarith)
  have hs : (-1 : ℝ) ≤ Real.sqrt 2 - 1 := by
    have := Real.sqrt_nonneg (2 : ℝ)
    linarith
  have hbern := rpow_one_add_le_one_add_mul_self hs ht0 ht1
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hpow : (1 + (Real.sqrt 2 - 1)) ^ ((2 : ℝ) / (m : ℝ)) =
      (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hbase : 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 := by ring
    rw [hbase, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp [hmne]
  rw [hpow] at hbern
  have hscale : (m : ℝ) * ((2 : ℝ) / (m : ℝ) * (Real.sqrt 2 - 1)) =
      2 * (Real.sqrt 2 - 1) := by field_simp [hmne]
  have hmul := mul_le_mul_of_nonneg_left hbern (le_of_lt hmpos)
  rw [mul_add, mul_one, hscale] at hmul
  linarith

theorem margin_numeric : (17 / 100 : ℝ) < 3 - 2 * Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  by_contra h
  have hge : (283 / 200 : ℝ) ≤ Real.sqrt 2 := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hge)
    (show 0 ≤ Real.sqrt 2 + 283 / 200 by linarith)
  nlinarith

end CubeWulff
