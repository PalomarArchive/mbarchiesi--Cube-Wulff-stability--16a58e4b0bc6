module

public import CubeWulffV2.GeometricSharpness
public import CubeWulffV2.ParallelRadiusDerivative
public import CubeWulffV2.RadiusAsymmetryTransfer
public import CubeWulffV2.RadiusExcessIntegral
public import CubeWulffV2.TheoremTwoRescaling

@[expose] public section

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- The sharpness bound for Theorem 1 also bounds an admissible coefficient of (7). -/
theorem scaledStabilityCoefficient_le_sharpness {n : ℕ} (hn : 2 ≤ n) {κ : ℝ}
    (hκ : ScaledStabilityCoefficient n κ) : κ ≤ 1 / (8 * ((n ^ 2 / 4 : ℕ) : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hunit (E : Set (Space n)) (hE : HasFinitePerimeter E) (hV : volume E = 1) :
      ((n : ℝ) * κ) * alpha n E ^ 2 ≤ deficit E := by
    have h := hκ E hE 1 zero_lt_one (by simpa using hV)
    simp only [cubeMismatch_one, one_pow, div_one, mul_one] at h
    unfold deficit
    calc
      _ = (n : ℝ) * (κ * alpha n E ^ 2) := by ring
      _ ≤ (n : ℝ) * (perimeter E / (n : ℝ) - 1) := mul_le_mul_of_nonneg_left h hn'.le
      _ = _ := by field_simp
  have hsharp := mainSharpness_floor n hn ((n : ℝ) * κ) hunit
  have h := div_le_div_of_nonneg_right hsharp hn'.le
  rwa [mul_div_cancel_left₀ _ hn'.ne', div_right_comm, div_self hn'.ne'] at h

theorem scaledStabilityCoefficient_le_inv_dimension {n : ℕ} (hn : 2 ≤ n) {κ : ℝ}
    (hκ : ScaledStabilityCoefficient n κ) : κ ≤ 1 / (n : ℝ) := by
  apply (scaledStabilityCoefficient_le_sharpness hn hκ).trans
  apply one_div_le_one_div_of_le (by positivity)
  have hsq : 4 ≤ n ^ 2 := by simpa using Nat.pow_le_pow_left hn 2
  have hself : n ≤ n ^ 2 := by simpa [pow_two] using Nat.le_mul_self n
  have hfloor : n ≤ 8 * (n ^ 2 / 4) := by omega
  exact_mod_cast hfloor

/-- A coefficient from (7) gives the all-radius excess estimate on finite-volume intervals. -/
theorem parallelRadiusExcess_lowerBound_of_coarea_coefficient {n : ℕ} (hn : 2 ≤ n)
    (hco : CubeParallelCoareaLaw n) {κ : ℝ} (hκ : ScaledStabilityCoefficient n κ)
    {E : Set (Space n)} (hE : NullMeasurableSet E volume) (hvol : volume E = 1)
    {r : ℝ} (hr : 0 < r) (hfin : volume (parallelSet n E r) ≠ ⊤) :
    (κ / 16 * alpha n E ^ 2) * (r / (1 + r)) ≤ parallelRadiusExcess n E r := by
  have hn0 : 0 < n := by omega
  have hmono := monotoneOn_parallelRadiusExcess hn0 hE hvol hfin
  rcases le_or_gt 0 κ with hκ0 | hκneg
  · rcases le_or_gt (asymmetryRadiusDeficit n E / 2) (parallelRadiusExcess n E r)
      with hlarge | hsmall
    · exact parallelRadiusExcess_lowerBound_of_large_coefficient hn0 hvol hr
        (scaledStabilityCoefficient_le_inv_dimension hn hκ) hlarge
    apply mul_radius_div_one_add_le_of_ae_deriv hr.le hmono (parallelRadiusExcess_zero hvol)
    filter_upwards [ae_parallelRadiusExcess_deriv_ge_of_coarea_coefficient hn0 hco hκ hE hvol hfin,
      ae_restrict_mem measurableSet_Ioo] with u hg hu
    have hasym := parallel_asymmetry_lowerBound hn0 hE hvol hu.1 hu.2.le hfin hsmall
    have hpos : 0 < 1 + u := by linarith [hu.1]
    have hnonneg : 0 ≤ alpha n E / (4 * (1 + u)) :=
      div_nonneg (alpha_nonneg n E) (by positivity)
    calc
      _ = κ * (alpha n E / (4 * (1 + u))) ^ 2 := by
        field_simp [hpos.ne']
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hasym 2) hκ0).trans
        (hg.2.1.trans hg.2.2)
  · have hnonneg := hmono ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
    rw [parallelRadiusExcess_zero hvol] at hnonneg
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hκneg.le (by norm_num))
        (sq_nonneg _)) (by positivity)).trans hnonneg

/-- Any admissible coefficient κ in (7) yields the coefficient κ / 16 in (10),
assuming only the cube parallel-set coarea law. This includes infinite-volume sums. -/
theorem stabilityCoefficientTransfer_of_coarea {n : ℕ} (hn : 2 ≤ n)
    (hco : CubeParallelCoareaLaw n) {κ : ℝ} (hκ : ScaledStabilityCoefficient n κ)
    {E : Set (Space n)} (hE : NullMeasurableSet E volume) (hvol : volume E = 1)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ENNReal.ofReal (1 + κ / 16 * (t * (1 - t) * alpha n E ^ 2)) ≤
      volume ((1 - t) • E + t • cube n) ^ ((1 : ℝ) / n) := by
  have h := interpolatedRadius_of_parallelRadiusExcess (by omega : 0 < n) E
    (fun _ hr hfin => parallelRadiusExcess_lowerBound_of_coarea_coefficient hn hco hκ hE hvol hr hfin)
    ht ht1
  rwa [show t * (1 - t) * (κ / 16 * alpha n E ^ 2) =
    κ / 16 * (t * (1 - t) * alpha n E ^ 2) by ring] at h

end CubeWulffV2
