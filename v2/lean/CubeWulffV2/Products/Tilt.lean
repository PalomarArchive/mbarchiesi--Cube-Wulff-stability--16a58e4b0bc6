module

public import CubeWulffV2.Products.Basics

@[expose] public section

/-! The normalized-indicator case of Lemma 8 used in Theorem 3. The set `S` has
finite positive measure, the probability density `p` is positive almost everywhere
on `S`, and `log p` is integrable there. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

set_option linter.unusedVariables false in
/-- Lemma 8, equation (55), with `q = χ_S / μ(S)`:
`γ ∫_G p ≤ ∫ q log (q / p) + ∫_G q`. -/
theorem tilt_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℝ}
    (hp : Measurable p) (hp0 : ∀ ω, 0 ≤ p ω) (hpint : Integrable p μ) (hp1 : ∫ ω, p ω ∂μ = 1)
    {S : Set Ω} (hS : MeasurableSet S) (hS0 : μ S ≠ 0) (hStop : μ S ≠ ∞)
    (hpos : ∀ᵐ ω ∂μ.restrict S, 0 < p ω)
    (hlog : IntegrableOn (fun ω => Real.log (p ω)) S μ)
    {G : Set Ω} (hG : MeasurableSet G) :
    tiltConstant * ∫ ω in G, p ω ∂μ ≤
      -((μ S).toReal)⁻¹ * ∫ ω in S, Real.log ((μ S).toReal * p ω) ∂μ +
        (μ (S ∩ G)).toReal / (μ S).toReal := by
  set s : ℝ := (μ S).toReal
  set σ : ℝ := ∫ ω in G, p ω ∂μ
  set γ : ℝ := tiltConstant
  set c : ℝ := 1 - γ * σ
  have hs : 0 < s := ENNReal.toReal_pos hS0 hStop
  have hσ_le : σ ≤ 1 := by
    rw [← hp1]
    exact setIntegral_le_integral hpint (Filter.Eventually.of_forall hp0)
  have hγ_pos : 0 < γ := tiltConstant_pos
  have hγ_lt : γ < 1 := tiltConstant_lt_one
  have hc : 0 < c := by
    have : γ * σ ≤ γ * 1 := mul_le_mul_of_nonneg_left hσ_le hγ_pos.le
    linarith
  have hlog_c : Real.log c ≤ -(γ * σ) := by
    have := Real.log_le_sub_one_of_pos hc
    linarith
  set u : Ω → ℝ := G.indicator (fun _ => (1 : ℝ))
  set q : Ω → ℝ := fun ω => p ω - γ * G.indicator p ω
  have hq_eq : ∀ ω, q ω = p ω * Real.exp (-u ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [q, u, γ, tiltConstant, indicator_of_mem hω]
      ring
    · simp only [q, u, indicator_of_notMem hω, neg_zero, Real.exp_zero, mul_zero, sub_zero,
        mul_one]
  have hq0 : ∀ ω, 0 ≤ q ω := by
    intro ω
    rw [hq_eq]
    exact mul_nonneg (hp0 ω) (Real.exp_pos _).le
  have hq_int : Integrable q μ := hpint.sub ((hpint.indicator hG).const_mul γ)
  have hq_integral : ∫ ω, q ω ∂μ = c := by
    have h1 : ∫ ω, q ω ∂μ = (∫ ω, p ω ∂μ) - ∫ ω, γ * G.indicator p ω ∂μ :=
      integral_sub hpint ((hpint.indicator hG).const_mul γ)
    rw [h1, hp1, integral_const_mul, integral_indicator hG]
  have hq_setIntegral : ∫ ω in S, q ω ∂μ ≤ c := by
    rw [← hq_integral]
    exact setIntegral_le_integral hq_int (Filter.Eventually.of_forall hq0)
  have hconst_int : ∀ a : ℝ, IntegrableOn (fun _ : Ω => a) S μ :=
    fun _ => integrableOn_const hStop (by simp)
  have hlog_sp_int : IntegrableOn (fun ω => Real.log (s * p ω)) S μ := by
    have hsum : IntegrableOn (fun ω => Real.log s + Real.log (p ω)) S μ :=
      (hconst_int (Real.log s)).add hlog
    refine hsum.congr_fun_ae ?_
    filter_upwards [hpos] with ω hω
    exact (Real.log_mul hs.ne' hω.ne').symm
  have hu_int : IntegrableOn (fun ω => u ω) S μ := (hconst_int 1).indicator hG
  have hu_integral : ∫ ω in S, u ω ∂μ = (μ (S ∩ G)).toReal := by
    change ∫ ω in S, G.indicator (fun _ => (1 : ℝ)) ω ∂μ = (μ (S ∩ G)).toReal
    rw [setIntegral_indicator hG, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, inter_comm]
  have h_ae_le : ∀ᵐ ω ∂μ.restrict S,
      Real.log (s * p ω) ≤ (u ω + (Real.log c - 1)) + (s / c) * q ω := by
    filter_upwards [hpos] with ω hω
    have hsqc : 0 < s * q ω / c := by
      rw [hq_eq]
      positivity
    have h1 := Real.log_le_sub_one_of_pos hsqc
    have h2 : Real.log (s * q ω / c) = Real.log (s * p ω) - u ω - Real.log c := by
      rw [hq_eq, Real.log_div (by positivity) hc.ne',
         ← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have h3 : s * q ω / c = (s / c) * q ω := by ring
    linarith
  have hu_c_int : IntegrableOn (fun ω => u ω + (Real.log c - 1)) S μ :=
    hu_int.add (hconst_int (Real.log c - 1))
  have hsq_int : IntegrableOn (fun ω => (s / c) * q ω) S μ :=
    hq_int.integrableOn.const_mul (s / c)
  have hrhs_int : IntegrableOn (fun ω => (u ω + (Real.log c - 1)) + (s / c) * q ω) S μ :=
    hu_c_int.add hsq_int
  have hint_le : ∫ ω in S, Real.log (s * p ω) ∂μ ≤
      ∫ ω in S, ((u ω + (Real.log c - 1)) + (s / c) * q ω) ∂μ :=
    integral_mono_ae hlog_sp_int hrhs_int h_ae_le
  have hrhs_eq : ∫ ω in S, ((u ω + (Real.log c - 1)) + (s / c) * q ω) ∂μ =
      (μ (S ∩ G)).toReal + s * (Real.log c - 1) + (s / c) * ∫ ω in S, q ω ∂μ := by
    rw [integral_add hu_c_int hsq_int,
      integral_add hu_int (hconst_int (Real.log c - 1)),
      hu_integral, setIntegral_const, Measure.real, smul_eq_mul, integral_const_mul]
  have hsc_pos : 0 ≤ s / c := div_nonneg hs.le hc.le
  have hsc_le : (s / c) * ∫ ω in S, q ω ∂μ ≤ s := by
    calc (s / c) * ∫ ω in S, q ω ∂μ ≤ (s / c) * c :=
          mul_le_mul_of_nonneg_left hq_setIntegral hsc_pos
      _ = s := div_mul_cancel₀ s hc.ne'
  have h_main : s * (γ * σ) ≤ -∫ ω in S, Real.log (s * p ω) ∂μ + (μ (S ∩ G)).toReal := by
    have : s * Real.log c ≤ s * (-(γ * σ)) := mul_le_mul_of_nonneg_left hlog_c hs.le
    linarith
  have h_div := mul_le_mul_of_nonneg_left h_main (inv_nonneg.2 hs.le)
  have h_lhs : s⁻¹ * (s * (γ * σ)) = γ * σ := inv_mul_cancel_left₀ hs.ne' (γ * σ)
  have h_rhs : s⁻¹ * (-∫ ω in S, Real.log (s * p ω) ∂μ + (μ (S ∩ G)).toReal) =
      -s⁻¹ * ∫ ω in S, Real.log (s * p ω) ∂μ + (μ (S ∩ G)).toReal / s := by
    ring
  linarith


end CubeWulffV2
