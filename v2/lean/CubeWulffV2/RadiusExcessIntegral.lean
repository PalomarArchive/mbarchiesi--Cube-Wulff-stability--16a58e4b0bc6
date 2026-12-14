module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace CubeWulffV2

open MeasureTheory Set

/-- Integrate the lower bound for the derivative of the monotone radius excess.
The integral of the derivative is bounded by the full increment, including any
jump at radius zero. -/
theorem mul_radius_div_one_add_le_of_ae_deriv {h : ℝ → ℝ} {r K : ℝ}
    (hr : 0 ≤ r) (hmono : MonotoneOn h (Icc 0 r)) (hzero : h 0 = 0)
    (hderiv : ∀ᵐ u ∂volume.restrict (Ioo 0 r), K / (1 + u) ^ 2 ≤ deriv h u) :
    K * (r / (1 + r)) ≤ h r := by
  let f (u : ℝ) := K / (1 + u) ^ 2
  have hone (u : ℝ) (hu : 0 ≤ u) : 1 + u ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one hu).ne'
  have hf : IntervalIntegrable f volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact continuousOn_const.div
      ((continuous_const.add continuous_id).pow 2).continuousOn
      (fun u hu => pow_ne_zero 2 (hone u hu.1))
  have hprimitive (u : ℝ) (hu : u ∈ uIcc 0 r) :
      HasDerivAt (fun v : ℝ => K * (v / (1 + v))) (f u) u := by
    rw [uIcc_of_le hr] at hu
    have hquot := (hasDerivAt_id u).fun_div ((hasDerivAt_id u).const_add 1) (hone u hu.1)
    simpa only [f, id_eq, one_mul, mul_one, add_sub_cancel_right, div_eq_mul_inv] using
      hquot.const_mul K
  have hcalc : (∫ u in (0 : ℝ)..r, f u) = K * (r / (1 + r)) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hprimitive hf
  rw [← uIcc_of_le hr] at hmono
  rw [restrict_Ioo_eq_restrict_Icc] at hderiv
  have hincrement := hmono.intervalIntegral_deriv_mem_uIcc
  have hnonneg : 0 ≤ h r - h 0 :=
    sub_nonneg.mpr (hmono (left_mem_uIcc) (right_mem_uIcc) hr)
  rw [uIcc_of_le hnonneg] at hincrement
  calc
    K * (r / (1 + r)) = ∫ u in (0 : ℝ)..r, f u := hcalc.symm
    _ ≤ ∫ u in (0 : ℝ)..r, deriv h u :=
      intervalIntegral.integral_mono_ae_restrict hr hf hmono.intervalIntegrable_deriv hderiv
    _ ≤ h r - h 0 := hincrement.2
    _ = h r := by rw [hzero, sub_zero]

end CubeWulffV2
