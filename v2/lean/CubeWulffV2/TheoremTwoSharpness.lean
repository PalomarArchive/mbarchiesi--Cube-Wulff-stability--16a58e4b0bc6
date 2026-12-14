module

public import CubeWulffV2.GeometricSharpness
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Field.Pointwise
public import Mathlib.Algebra.Module.PointwisePi

@[expose] public section

/-! Even-dimensional box sharpness for the cube Brunn–Minkowski inequality. -/

namespace CubeWulffV2

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

/-- The unit-volume box with equally many sides of length `exp ε` and `exp (-ε)`. -/
noncomputable def bmSharpnessBox (m : ℕ) (ε : ℝ) : Set (Space (m + m)) :=
  centeredBox (m + m) (bipartiteLengths m m ε (-ε))

theorem volume_bmSharpnessBox (m : ℕ) (ε : ℝ) :
    volume (bmSharpnessBox m ε) = 1 :=
  volume_bipartiteBox m m ε (-ε) (by ring)

theorem alpha_bmSharpnessBox (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    alpha (m + m) (bmSharpnessBox m ε) = 2 * (1 - Real.exp (-(m : ℝ) * ε)) := by
  unfold bmSharpnessBox
  rw [alpha_centeredBox (m + m) _ (bipartiteLengths_pos m m _ _)
    (volume_bmSharpnessBox m ε)]
  rw [bipartiteLengths_overlap_pos m m _ _ hε.le (neg_nonpos.mpr hε.le)]
  congr 2
  congr 1
  ring

private theorem centeredBox_smul {n : ℕ} (ℓ : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    r • centeredBox n ℓ = centeredBox n (fun i => r * ℓ i) := by
  rw [centeredBox_eq_pi, smul_pi₀ _ _ hr.ne', centeredBox_eq_pi]
  congr 1
  funext i
  change r • Ioo (-(ℓ i / 2)) (ℓ i / 2) = _
  rw [LinearOrderedField.smul_Ioo hr]
  congr 1 <;> ring

private theorem centeredBox_add {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    centeredBox n a + centeredBox n b = centeredBox n (fun i => a i + b i) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    have hyi := hy i
    have hzi := hz i
    change _ < y i + z i ∧ y i + z i < _
    constructor <;> linarith [hyi.1, hyi.2, hzi.1, hzi.2]
  · intro hx
    let u (i : Fin n) := a i / (a i + b i)
    have hu (i) : 0 < u i := div_pos (ha i) (add_pos (ha i) (hb i))
    have hv (i) : 1 - u i = b i / (a i + b i) := by
      dsimp [u]
      field_simp [(add_pos (ha i) (hb i)).ne']
      ring
    have hvp (i) : 0 < 1 - u i := hv i ▸ div_pos (hb i) (add_pos (ha i) (hb i))
    refine ⟨fun i => u i * x i, ?_, fun i => (1 - u i) * x i, ?_, ?_⟩
    · intro i
      have hui : u i * (a i + b i) = a i :=
        div_mul_cancel₀ _ (add_pos (ha i) (hb i)).ne'
      have h₁ := mul_lt_mul_of_pos_left (hx i).1 (hu i)
      have h₂ := mul_lt_mul_of_pos_left (hx i).2 (hu i)
      rw [mul_neg, ← mul_div_assoc, hui] at h₁
      rw [← mul_div_assoc, hui] at h₂
      exact ⟨h₁, h₂⟩
    · intro i
      have hvi : (1 - u i) * (a i + b i) = b i := by
        rw [hv, div_mul_cancel₀ _ (add_pos (ha i) (hb i)).ne']
      have h₁ := mul_lt_mul_of_pos_left (hx i).1 (hvp i)
      have h₂ := mul_lt_mul_of_pos_left (hx i).2 (hvp i)
      rw [mul_neg, ← mul_div_assoc, hvi] at h₁
      rw [← mul_div_assoc, hvi] at h₂
      exact ⟨h₁, h₂⟩
    · ext i
      change u i * x i + (1 - u i) * x i = x i
      ring

private theorem bmSharpnessBox_interpolation {m : ℕ} (ε : ℝ) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    (1 - t) • bmSharpnessBox m ε + t • cube (m + m) =
      centeredBox (m + m) (fun i => (1 - t) * bipartiteLengths m m ε (-ε) i + t) := by
  have hc : cube (m + m) = centeredBox (m + m) (fun _ => 1) := by
    rw [cube_eq_pi, centeredBox_eq_pi]
  have ht' := sub_pos.mpr ht1
  rw [bmSharpnessBox, hc, centeredBox_smul _ ht', centeredBox_smul _ ht,
    centeredBox_add
      (fun i => mul_pos ht' (bipartiteLengths_pos m m _ _ i))
      (fun _ => mul_pos ht zero_lt_one)]
  simp only [mul_one]

/-- The radicand in the exact volume-radius formula for the interpolated boxes. -/
noncomputable def bmSharpnessRadicand (t ε : ℝ) : ℝ :=
  1 + 2 * t * (1 - t) * (Real.cosh ε - 1)

private theorem bmSharpnessRadicand_eq (t ε : ℝ) :
    bmSharpnessRadicand t ε =
      ((1 - t) * Real.exp ε + t) * ((1 - t) * Real.exp (-ε) + t) := by
  unfold bmSharpnessRadicand
  have he : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.cosh_eq]
  linear_combination -((1 - t) ^ 2) * he

/-- Exact Brunn–Minkowski volume radius of the interpolated even-dimensional box. -/
theorem volumeRadius_bmSharpnessBox {m : ℕ} (hm : 0 < m) (ε : ℝ) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    volume ((1 - t) • bmSharpnessBox m ε + t • cube (m + m)) ^
      ((1 : ℝ) / (m + m : ℕ)) = ENNReal.ofReal (Real.sqrt (bmSharpnessRadicand t ε)) := by
  have ht' := sub_pos.mpr ht1
  have hlen (i) : 0 ≤ (1 - t) * bipartiteLengths m m ε (-ε) i + t :=
    (add_pos (mul_pos ht' (bipartiteLengths_pos m m _ _ i)) ht).le
  have hRad : 0 ≤ bmSharpnessRadicand t ε := by
    rw [bmSharpnessRadicand_eq]
    positivity
  have hpow : (Real.sqrt (bmSharpnessRadicand t ε)) ^ (m + m) =
      bmSharpnessRadicand t ε ^ m := by
    rw [← two_mul m, pow_mul, Real.sq_sqrt hRad]
  have hprod :
      (∏ i : Fin (m + m), ((1 - t) * bipartiteLengths m m ε (-ε) i + t)) =
        bmSharpnessRadicand t ε ^ m := by
    rw [bmSharpnessRadicand_eq, Fin.prod_univ_add, mul_pow]
    simp only [bipartiteLengths, Fin.append_left, Fin.append_right, Finset.prod_const,
      Finset.card_fin]
  rw [bmSharpnessBox_interpolation ε ht ht1, volume_centeredBox,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hlen i), hprod, ← hpow,
    ENNReal.ofReal_pow (Real.sqrt_nonneg _), one_div, ENNReal.pow_rpow_inv_natCast (by omega)]

private theorem bmSharpness_asymmetry_tendsto (m : ℕ) :
    Tendsto (fun ε : ℝ => alpha (m + m) (bmSharpnessBox m ε) / ε)
      (𝓝[>] 0) (𝓝 ((m + m : ℕ) : ℝ)) := by
  have h := (exp_slope_right (-(m : ℝ))).const_mul (-2 : ℝ)
  have heq : -(2 : ℝ) * -(m : ℝ) = ((m + m : ℕ) : ℝ) := by push_cast; ring
  rw [heq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [alpha_bmSharpnessBox m ε hε]
  ring

private theorem bmSharpness_radiusExcess_tendsto {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    Tendsto (fun ε : ℝ => (Real.sqrt (bmSharpnessRadicand t ε) - 1) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (t * (1 - t) / 2)) := by
  have h₁ : Tendsto (fun ε : ℝ => Real.sqrt (bmSharpnessRadicand t ε) + 1)
      (𝓝[>] 0) (𝓝 (2 : ℝ)) := by
    have hcont : Continuous (fun ε : ℝ => Real.sqrt (bmSharpnessRadicand t ε) + 1) := by
      unfold bmSharpnessRadicand
      fun_prop
    simpa [bmSharpnessRadicand, one_add_one_eq_two] using
      hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
        𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have h₂ := (cosh_scaled_tendsto 1).const_mul (2 * t * (1 - t))
  have hlim := h₂.div h₁ (by norm_num : (2 : ℝ) ≠ 0)
  have heq : (2 * t * (1 - t)) * ((1 : ℝ) ^ 2 / 2) / 2 = t * (1 - t) / 2 := by ring
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hRad : 0 ≤ bmSharpnessRadicand t ε := by
    rw [bmSharpnessRadicand_eq]
    have := sub_pos.mpr ht1
    positivity
  have hs : Real.sqrt (bmSharpnessRadicand t ε) + 1 ≠ 0 := by positivity
  have he : Real.sqrt (bmSharpnessRadicand t ε) ^ 2 =
      1 + 2 * t * (1 - t) * (Real.cosh ε - 1) := Real.sq_sqrt hRad
  change 0 < ε at hε
  simp only [Pi.div_apply, one_mul]
  field_simp [hε.ne', hs]
  linear_combination -he

/-- The sharpness ratio for each fixed interpolation parameter, in dimension
`n = m + m`. The numerator uses the volume of the actual Minkowski sum. -/
theorem tendsto_bmSharpnessRatio {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    Tendsto (fun ε : ℝ =>
      ((volume ((1 - t) • bmSharpnessBox m ε + t • cube (m + m)) ^
        ((1 : ℝ) / (m + m : ℕ))).toReal - 1) /
        (t * (1 - t) * alpha (m + m) (bmSharpnessBox m ε) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * ((m + m : ℕ) : ℝ) ^ 2))) := by
  let n : ℝ := ((m + m : ℕ) : ℝ)
  have ht' := sub_pos.mpr ht1
  have hn : 0 < n := by dsimp [n]; positivity
  have hα := (bmSharpness_asymmetry_tendsto m).pow 2 |>.const_mul (t * (1 - t))
  have h := (bmSharpness_radiusExcess_tendsto ht ht1).div hα
    (show t * (1 - t) * n ^ 2 ≠ 0 by positivity)
  have hlimit : (t * (1 - t) / 2) / (t * (1 - t) * n ^ 2) = 1 / (2 * n ^ 2) := by
    field_simp [ht.ne', ht'.ne', hn.ne']
  rw [hlimit] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  rw [volumeRadius_bmSharpnessBox hm ε ht ht1, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  simp only [Pi.div_apply, div_pow]
  rw [show t * (1 - t) * (alpha (m + m) (bmSharpnessBox m ε) ^ 2 / ε ^ 2) =
      (t * (1 - t) * alpha (m + m) (bmSharpnessBox m ε) ^ 2) / ε ^ 2 by ring]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hε.ne')]

private theorem alpha_bmSharpnessBox_pos {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    0 < alpha (m + m) (bmSharpnessBox m ε) := by
  rw [alpha_bmSharpnessBox m ε hε]
  have he : Real.exp (-(m : ℝ) * ε) < 1 := Real.exp_lt_one_iff.mpr (by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hmR) hε)
  linarith

/-- Every quadratic coefficient valid for a fixed interpolation parameter is
at most `1 / (2n²)` in every positive even dimension. -/
theorem bm_quadratic_coefficient_le {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (c : ℝ)
    (h : ∀ E : Set (Space n), NullMeasurableSet E volume → volume E = 1 →
      ENNReal.ofReal (1 + t * (1 - t) * c * alpha n E ^ 2) ≤
        volume ((1 - t) • E + t • cube n) ^ ((1 : ℝ) / n)) :
    c ≤ 1 / (2 * (n : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 0 < m := by omega
  have ht' := sub_pos.mpr ht1
  refine ge_of_tendsto (tendsto_bmSharpnessRatio hm ht ht1) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hi := h (bmSharpnessBox m ε)
    (measurableSet_centeredBox _ _).nullMeasurableSet (volume_bmSharpnessBox m ε)
  rw [volumeRadius_bmSharpnessBox hm ε ht ht1,
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at hi
  rw [volumeRadius_bmSharpnessBox hm ε ht ht1, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hα := alpha_bmSharpnessBox_pos hm hε
  apply (le_div_iff₀ (by positivity)).2
  linarith [hi]

/-- No positive coefficient gives a smaller power of the asymmetry for a
fixed interpolation parameter in positive even dimension. -/
theorem bm_no_positive_coefficient_of_power_lt_two {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {p : ℝ} (hp : p < 2) (c : ℝ)
    (h : ∀ E : Set (Space n), NullMeasurableSet E volume → volume E = 1 →
      ENNReal.ofReal (1 + t * (1 - t) * c * alpha n E ^ p) ≤
        volume ((1 - t) • E + t • cube n) ^ ((1 : ℝ) / n)) :
    c ≤ 0 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 0 < m := by omega
  have ht' := sub_pos.mpr ht1
  have hεlim : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hαlim : Tendsto (fun ε : ℝ => alpha (m + m) (bmSharpnessBox m ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hprod := (bmSharpness_asymmetry_tendsto m).mul hεlim
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_mul_cancel₀ _ (ne_of_gt hε)
  have hpowlim := (Real.continuousAt_rpow_const 0 (2 - p) (.inr (by linarith))).tendsto.comp hαlim
  rw [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] at hpowlim
  have hratio := (tendsto_bmSharpnessRatio hm ht ht1).mul hpowlim
  rw [mul_zero] at hratio
  refine ge_of_tendsto hratio ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hα := alpha_bmSharpnessBox_pos hm hε
  have hi := h (bmSharpnessBox m ε)
    (measurableSet_centeredBox _ _).nullMeasurableSet (volume_bmSharpnessBox m ε)
  rw [volumeRadius_bmSharpnessBox hm ε ht ht1,
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at hi
  simp only [Function.comp_apply]
  rw [volumeRadius_bmSharpnessBox hm ε ht ht1, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.rpow_sub hα, Real.rpow_two]
  have hαp := Real.rpow_pos_of_pos hα p
  rw [div_mul_div_comm]
  have hα2 : alpha (m + m) (bmSharpnessBox m ε) ^ 2 ≠ 0 := by positivity
  rw [mul_assoc, mul_comm (alpha (m + m) (bmSharpnessBox m ε) ^ 2), ← mul_assoc,
    mul_div_mul_right _ _ hα2]
  apply (le_div_iff₀ (by positivity)).2
  linarith [hi]

end CubeWulffV2
