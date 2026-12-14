module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Pinsker's inequality for finite weighted sums, used in Lemma 2. -/

namespace CubeWulffV2

open Real Set


noncomputable def pinskerAux (x : ℝ) : ℝ := (4/3 + 2*x/3) * (x * log x - x + 1) - (x - 1)^2
noncomputable def pinskerAux' (x : ℝ) : ℝ := 2/3 * (x * log x - x + 1) + (4/3 + 2*x/3) * log x - 2*(x-1)

private lemma hasDerivAt_klFun {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => x * log x - x + 1) (log x) x := by
  have := (((hasDerivAt_id' x).mul (hasDerivAt_log hx.ne')).sub (hasDerivAt_id' x)).add_const 1
  convert this using 1; field_simp; ring

lemma hasDerivAt_pinskerAux {x : ℝ} (hx : 0 < x) : HasDerivAt pinskerAux (pinskerAux' x) x := by
  have h2 : HasDerivAt (fun x : ℝ => 4/3 + 2*x/3) (2/3) x := by
    have := (((hasDerivAt_id' x).const_mul (2:ℝ)).div_const 3).const_add (4/3:ℝ)
    convert this using 1; ring
  have h3 : HasDerivAt (fun x : ℝ => (x-1)^2) (2*(x-1)) x := by
    have := ((hasDerivAt_id' x).sub_const 1).pow 2
    convert this using 1; simp
  have := (h2.mul (hasDerivAt_klFun hx)).sub h3
  unfold pinskerAux pinskerAux'; convert this using 1

lemma hasDerivAt_pinskerAux' {x : ℝ} (hx : 0 < x) : HasDerivAt pinskerAux' (4/3 * (log x + 1/x - 1)) x := by
  have h2 : HasDerivAt (fun x : ℝ => (4/3 + 2*x/3) * log x) (2/3 * log x + (4/3 + 2*x/3) / x) x := by
    have h := ((((hasDerivAt_id' x).const_mul (2:ℝ)).div_const 3).const_add (4/3:ℝ)).mul (hasDerivAt_log hx.ne')
    convert h using 1; field_simp
  have h3 : HasDerivAt (fun x : ℝ => 2*(x-1)) 2 x := by
    have := ((hasDerivAt_id' x).sub_const 1).const_mul (2:ℝ)
    convert this using 1; ring
  have := (((hasDerivAt_klFun hx).const_mul (2/3:ℝ)).add h2).sub h3
  unfold pinskerAux'; convert this using 1; field_simp; ring

lemma pinskerAux'_mono : MonotoneOn pinskerAux' (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun x hx => (hasDerivAt_pinskerAux' hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioi] at hx; exact (hasDerivAt_pinskerAux' hx).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Ioi] at hx; rw [(hasDerivAt_pinskerAux' hx).deriv]
    have := one_sub_inv_le_log_of_pos hx; have : 0 < x := hx
    rw [one_div]; nlinarith

/-- The sq_sub_one_le_mul_klFun inequality behind Pinsker's inequality. -/
theorem sq_sub_one_le_mul_klFun (x : ℝ) (hx : 0 < x) : (x - 1)^2 ≤ (4/3 + 2*x/3) * (x * log x - x + 1) := by
  have h1 : pinskerAux' 1 = 0 := by simp [pinskerAux']
  have hpinskerAux1 : pinskerAux 1 = 0 := by simp [pinskerAux]
  suffices 0 ≤ pinskerAux x by unfold pinskerAux at this; linarith
  rcases le_total x 1 with hle | hle
  · have : AntitoneOn pinskerAux (Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
      · exact fun y hy => (hasDerivAt_pinskerAux (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy
        exact (hasDerivAt_pinskerAux (hx.trans hy.1)).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy; rw [(hasDerivAt_pinskerAux (hx.trans hy.1)).deriv, ← h1]
        exact pinskerAux'_mono (hx.trans hy.1) (Set.mem_Ioi.2 (by norm_num : (0:ℝ) < 1)) hy.2.le
    have := this ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle; linarith
  · have : MonotoneOn pinskerAux (Icc 1 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
      · exact fun y hy => (hasDerivAt_pinskerAux (lt_of_lt_of_le one_pos hy.1)).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy
        exact (hasDerivAt_pinskerAux (one_pos.trans hy.1)).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy; rw [(hasDerivAt_pinskerAux (one_pos.trans hy.1)).deriv, ← h1]
        exact pinskerAux'_mono (Set.mem_Ioi.2 (by norm_num : (0:ℝ) < 1)) (one_pos.trans hy.1) hy.1.le
    have := this ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle; linarith

open Finset in
/-- Pinsker's inequality for finite weighted sums, in the form used in Lemma 2. -/
theorem discretePinsker {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k)
    (hw1 : ∑ k ∈ s, w k = 1) (hf : ∀ k ∈ s, 0 < f k) (hf1 : ∑ k ∈ s, w k * f k = 1) :
    (∑ k ∈ s, w k * max (1 - f k) 0)^2 ≤ (1/2) * ∑ k ∈ s, w k * log (1 / f k) := by
  set A : ι → ℝ := fun k => w k * f k * (4/3 + 2 * (1 / f k)/3)
  set B : ι → ℝ := fun k => w k * f k * ((1/f k) * log (1/f k) - 1/f k + 1)
  have hB0 : ∀ k ∈ s, 0 ≤ (1/f k) * log (1/f k) - 1/f k + 1 := by
    intro k hk
    have hg : 0 < 1 / f k := one_div_pos.2 (hf k hk)
    have := sq_sub_one_le_mul_klFun (1 / f k) hg
    nlinarith [sq_nonneg (1/f k - 1)]
  have hA : 0 ≤ ∑ k ∈ s, A k := sum_nonneg fun k hk => by
    have := hf k hk; have := hw k hk; positivity
  have hAsum : ∑ k ∈ s, A k = 2 := by
    have : ∀ k ∈ s, A k = 4/3 * (w k * f k) + 2/3 * w k := by
      intro k hk; have := (hf k hk).ne'; simp only [A]; field_simp
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, hf1, hw1]; norm_num
  have hBsum : ∑ k ∈ s, B k = ∑ k ∈ s, w k * log (1 / f k) := by
    have : ∀ k ∈ s, B k = w k * log (1 / f k) - w k + w k * f k := by
      intro k hk; have := (hf k hk).ne'; simp only [B]; field_simp
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, hf1, hw1]; ring
  have habs : ∑ k ∈ s, w k * |1 - f k| = 2 * ∑ k ∈ s, w k * max (1 - f k) 0 := by
    have h0 : ∑ k ∈ s, w k * (1 - f k) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hw1, hf1, sub_self]
    have : ∀ k ∈ s, w k * |1 - f k| = 2 * (w k * max (1 - f k) 0) - w k * (1 - f k) := by
      intro k _
      rcases le_total (1 - f k) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h]; ring
      · rw [abs_of_nonneg h, max_eq_left h]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, h0, sub_zero]
  have hpt : ∀ k ∈ s, w k * |1 - f k| ≤ √(A k) * √(B k) := by
    intro k hk
    have hfk := hf k hk; have hwk := hw k hk
    have hg : 0 < 1 / f k := one_div_pos.2 hfk
    have hsc := sq_sub_one_le_mul_klFun (1 / f k) hg
    rw [← Real.sqrt_mul (by positivity)]
    have : A k * B k = (w k * f k)^2 * ((4/3 + 2*(1/f k)/3) * ((1/f k) * log (1/f k) - 1/f k + 1)) := by
      simp only [A, B]; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h1 : |1 - f k| = f k * |1 / f k - 1| := by
      rw [show 1 - f k = f k * (1 / f k - 1) by field_simp, abs_mul, abs_of_pos hfk]
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (by linarith)) (by positivity)
  have hCS := (sum_le_sum hpt).trans (Real.sum_mul_le_sqrt_mul_sqrt s (fun k => √(A k)) (fun k => √(B k)))
  rw [sum_congr rfl (fun k hk => Real.sq_sqrt (by have := hf k hk; have := hw k hk; positivity : 0 ≤ A k)),
    sum_congr rfl (fun k hk => Real.sq_sqrt (mul_nonneg (mul_nonneg (hw k hk) (hf k hk).le) (hB0 k hk))),
    habs, hAsum, hBsum] at hCS
  have hK : 0 ≤ ∑ k ∈ s, w k * log (1 / f k) := hBsum ▸ sum_nonneg fun k hk =>
    mul_nonneg (mul_nonneg (hw k hk) (hf k hk).le) (hB0 k hk)
  have hδ : 0 ≤ ∑ k ∈ s, w k * max (1 - f k) 0 := sum_nonneg fun k hk => mul_nonneg (hw k hk) (le_max_right _ _)
  have := pow_le_pow_left₀ (by positivity) hCS 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hK] at this
  linarith

end CubeWulffV2
