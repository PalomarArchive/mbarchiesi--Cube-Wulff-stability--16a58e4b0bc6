module

public import CubeWulff.TheoremTwo
public import CubeWulff.ParallelRadius
public import CubeWulff.ConcentrationInterpolation

@[expose] public section

namespace CubeWulff

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- Rescale a finite expansion radius estimate to interpolation for any chosen representative. -/
theorem interpolatedRadius_of_parallelRadiusExcess {n : ℕ} (hn : 0 < n)
    (E : Set (Space n)) {c : ℝ}
    (hbound : ∀ (r : ℝ), 0 < r → volume (parallelSet n E r) ≠ ⊤ →
      c * (r / (1 + r)) ≤ parallelRadiusExcess n E r)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ENNReal.ofReal (1 + t * (1 - t) * c) ≤ volume ((1 - t) • E + t • cube n) ^ ((1 : ℝ) / n) := by
  let r := t / (1 - t)
  have hd : 0 < 1 - t := sub_pos.mpr ht1
  have hr : 0 < r := div_pos ht hd
  have htr : (1 - t) * r = t := by dsimp [r]; field_simp
  have hsum : dilateSet (1 - t) (parallelSet n E r) = (1 - t) • E + t • cube n := by
    rw [parallelSet_of_pos n E hr, dilate_cubeExpansion E hd hr, htr]
  rw [← hsum]
  have hn0 : n ≠ 0 := by omega
  have hq : 0 < (1 : ℝ) / n := by positivity
  by_cases hfin : volume (parallelSet n E r) = ⊤
  · rw [volume_dilateSet hd, hfin, ENNReal.mul_top
      (by positivity : ENNReal.ofReal ((1 - t) ^ n) ≠ 0), ENNReal.top_rpow_of_pos hq]
    exact le_top
  have hrtr : r / (1 + r) = t := by
    apply (div_eq_iff (by positivity : 1 + r ≠ 0)).2
    linarith
  have ha := hbound r hr hfin
  rw [hrtr] at ha
  unfold parallelRadiusExcess at ha
  have hscaled := mul_le_mul_of_nonneg_left ha hd.le
  have hineq : 1 + t * (1 - t) * c ≤
      (1 - t) * parallelVolumeRadius n E r := by
    have heq : (1 - t) * (1 + r) = 1 := by linarith
    calc
      _ = (1 - t) * (1 + r) +
          (1 - t) * (c * t) := by rw [heq]; ring
      _ ≤ _ := by linarith
  have hvol : volume (dilateSet (1 - t) (parallelSet n E r)) =
      ENNReal.ofReal (((1 - t) * parallelVolumeRadius n E r) ^ n) := by
    rw [volume_dilateSet hd, mul_pow, parallelVolumeRadius_pow (by omega : 0 < n),
      ENNReal.ofReal_mul (pow_nonneg hd.le n), ENNReal.ofReal_toReal hfin]
  rw [hvol, ENNReal.ofReal_pow (by unfold parallelVolumeRadius; positivity), one_div,
    ENNReal.pow_rpow_inv_natCast hn0]
  exact ENNReal.ofReal_le_ofReal hineq

/-- The finite expansion radius estimate implies Theorem 2 for every representative. -/
theorem theoremTwo_of_parallelRadiusExcess
    (hbound : ∀ (n : ℕ), 2 ≤ n → ∀ (E : Set (Space n)),
      NullMeasurableSet E volume → volume E = 1 → ∀ (r : ℝ), 0 < r →
      volume (parallelSet n E r) ≠ ⊤ →
      alpha n E ^ 2 / (1152 * (n : ℝ) ^ 2) * (r / (1 + r)) ≤ parallelRadiusExcess n E r) :
    TheoremTwo := by
  intro n hn E hE hu t ht ht1
  simpa only [mul_div_assoc] using
    interpolatedRadius_of_parallelRadiusExcess (by omega : 0 < n) E (hbound n hn E hE hu) ht ht1

/-- Theorem 2 implies the stated volume bound for the interpolated sum. -/
theorem interpolatedVolume_of_theoremTwo (h : TheoremTwo) {n : ℕ} (hn : 2 ≤ n)
    {E : Set (Space n)} (hE : NullMeasurableSet E volume) (hu : volume E = 1)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ENNReal.ofReal (1 + t * (1 - t) * alpha n E ^ 2 / (1152 * (n : ℝ))) ≤
      volume ((1 - t) • E + t • cube n) := by
  let δ := t * (1 - t) * alpha n E ^ 2 / (1152 * (n : ℝ) ^ 2)
  have hd : 0 < 1 - t := sub_pos.mpr ht1
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hp := pow_le_pow_left' (h n hn E hE hu t ht ht1) n
  rw [one_div, ENNReal.rpow_inv_natCast_pow hn0, ← ENNReal.ofReal_pow
    (show 0 ≤ 1 + δ by positivity)] at hp
  have hlinear : t * (1 - t) * alpha n E ^ 2 / (1152 * (n : ℝ)) = (n : ℝ) * δ := by
    dsimp [δ]
    field_simp
  rw [hlinear]
  exact (ENNReal.ofReal_le_ofReal (one_add_mul_le_pow (by linarith : -2 ≤ δ) n)).trans hp

/-- The all-radii volume estimate in equation (7), expressed without subtracting
extended nonnegative volumes. -/
def TheoremTwoVolumeCorollary : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (E : Set (Space n)), NullMeasurableSet E volume → volume E = 1 →
    ∀ (r : ℝ), 0 < r →
      ENNReal.ofReal ((1 + r) ^ n + r * (1 + r) ^ (n - 2) * alpha n E ^ 2 / (1152 * (n : ℝ))) ≤
        volume (cubeExpansion n E r)

/-- Rescaling the interpolated volume inequality gives equation (7) at every positive radius. -/
theorem theoremTwoVolumeCorollary_of_theoremTwo (h : TheoremTwo) :
    TheoremTwoVolumeCorollary := by
  intro n hn E hE hu r hr
  let t := r / (1 + r)
  have hc : 0 < 1 + r := by positivity
  have ht : 0 < t := div_pos hr hc
  have ht1 : t < 1 := (div_lt_one hc).2 (by linarith)
  have hd : 0 < 1 - t := sub_pos.mpr ht1
  have hone : 1 - t = (1 + r)⁻¹ := by dsimp [t]; field_simp; ring
  have htr : (1 - t) * r = t := by rw [hone]; simp [t, div_eq_mul_inv, mul_comm]
  have hsum := dilate_cubeExpansion E hd hr
  rw [htr] at hsum
  have hb := interpolatedVolume_of_theoremTwo h hn hE hu ht ht1
  rw [← hsum, volume_dilateSet hd] at hb
  have hmul := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ ENNReal.ofReal ((1 + r) ^ n) from zero_le)
  have hcancel : (1 + r) * (1 - t) = 1 := by rw [hone, mul_inv_cancel₀ hc.ne']
  have hfactor : ENNReal.ofReal ((1 + r) ^ n) * ENNReal.ofReal ((1 - t) ^ n) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hc.le n), ← mul_pow, hcancel, one_pow, ENNReal.ofReal_one]
  rw [← mul_assoc, hfactor, one_mul, ← ENNReal.ofReal_mul (pow_nonneg hc.le n)] at hmul
  have hpow : (1 + r) ^ n = (1 + r) ^ (n - 2) * (1 + r) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hformula : (1 + r) ^ n * (t * (1 - t) * alpha n E ^ 2 / (1152 * (n : ℝ))) =
      r * (1 + r) ^ (n - 2) * alpha n E ^ 2 / (1152 * (n : ℝ)) := by
    rw [hpow, hone]
    dsimp [t]
    field_simp
  rwa [mul_add, mul_one, hformula] at hmul

end CubeWulff
