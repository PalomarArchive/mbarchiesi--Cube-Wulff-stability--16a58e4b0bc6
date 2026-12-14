module

public import CubeWulffV2.Main
public import CubeWulffV2.PerimeterScaling

@[expose] public section

/-! Cube stability at arbitrary positive volume. -/

namespace CubeWulffV2

open MeasureTheory

/-- The scale-invariant inequality for a volume-matched cube of side length `a`. -/
theorem scaled_stability {n : ℕ} (hn : 2 ≤ n) {E : Set (Space n)}
    (hE : HasFinitePerimeter E) {a : ℝ} (ha : 0 < a)
    (hv : volume E = ENNReal.ofReal a ^ n) :
    cubeMismatch n E a ^ 2 ≤ 4 * (n : ℝ) * a ^ (n + 1) *
      (perimeter E - n * a ^ (n - 1)) := by
  have hc : 0 < a⁻¹ := inv_pos.mpr ha
  have hn' : 0 < n := by omega
  have hnorm : volume (dilateSet a⁻¹ E) = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [volume_dilateSet_real hc, hv, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha.ne')]
  have hmatch : alpha n (dilateSet a⁻¹ E) = cubeMismatch n E a / a ^ n := by
    have h := cubeMismatch_dilateSet hc E a
    rw [inv_mul_cancel₀ ha.ne', cubeMismatch_one] at h
    simpa only [inv_pow, div_eq_mul_inv, mul_comm] using h
  have hu := mainLowerBound n hn _ (hE.dilateSet hn' hc) hnorm
  have hs : alpha n (dilateSet a⁻¹ E) ^ 2 ≤
      4 * (n : ℝ) * (perimeter (dilateSet a⁻¹ E) - n) := by
    have hdiv : alpha n (dilateSet a⁻¹ E) ^ 2 / (4 * (n : ℝ)) ≤
        perimeter (dilateSet a⁻¹ E) - n := by
      simpa only [deficit, one_div, div_eq_mul_inv, one_mul, mul_comm] using hu
    simpa only [mul_comm] using (div_le_iff₀ (by positivity)).mp hdiv
  rw [hmatch, perimeter_dilateSet hn' hc, inv_pow] at hs
  have hper : (a ^ (n - 1))⁻¹ * perimeter E = perimeter E / a ^ (n - 1) := by ring
  rw [hper, div_pow, div_le_iff₀ (sq_pos_of_pos (pow_pos ha n))] at hs
  have hpow : (a ^ n) ^ 2 = a ^ (n + 1) * a ^ (n - 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hid : 4 * (n : ℝ) * (perimeter E / a ^ (n - 1) - n) * (a ^ n) ^ 2 =
      4 * (n : ℝ) * a ^ (n + 1) * (perimeter E - n * a ^ (n - 1)) := by
    rw [hpow]
    field_simp
  rwa [hid] at hs

/-- Equation (7), with both the mismatch and the perimeter normalized by volume. -/
theorem normalized_scaled_stability {n : ℕ} (hn : 2 ≤ n) {E : Set (Space n)}
    (hE : HasFinitePerimeter E) {a : ℝ} (ha : 0 < a)
    (hv : volume E = ENNReal.ofReal a ^ n) :
    (cubeMismatch n E a / a ^ n) ^ 2 / (4 * (n : ℝ) ^ 2) ≤
      perimeter E / ((n : ℝ) * a ^ (n - 1)) - 1 := by
  apply (div_le_iff₀ (by positivity : 0 < 4 * (n : ℝ) ^ 2)).2
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos (pow_pos ha n))).2
  have hpow : (a ^ n) ^ 2 = a ^ (n + 1) * a ^ (n - 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  apply (scaled_stability hn hE ha hv).trans_eq
  rw [hpow]
  field_simp

/-- Admissibility of a coefficient in equation (7) at every positive volume. -/
def ScaledStabilityCoefficient (n : ℕ) (κ : ℝ) : Prop :=
  ∀ (E : Set (Space n)), HasFinitePerimeter E → ∀ (a : ℝ), 0 < a →
    volume E = ENNReal.ofReal a ^ n →
    κ * (cubeMismatch n E a / a ^ n) ^ 2 ≤ perimeter E / ((n : ℝ) * a ^ (n - 1)) - 1

theorem scaledStabilityCoefficient_default {n : ℕ} (hn : 2 ≤ n) :
    ScaledStabilityCoefficient n (1 / (4 * (n : ℝ) ^ 2)) := by
  intro E hE a ha hv
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using normalized_scaled_stability hn hE ha hv

end CubeWulffV2
