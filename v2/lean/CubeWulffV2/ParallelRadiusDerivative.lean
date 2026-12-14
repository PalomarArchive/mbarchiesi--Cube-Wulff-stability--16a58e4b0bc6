module

public import CubeWulffV2.CoareaSlope
public import CubeWulffV2.ParallelCoarea
public import CubeWulffV2.ParallelPerimeterLimit
public import CubeWulffV2.ScaledStability
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Differential growth of the parallel-volume radius from the cube case of
Barchiesi–Julin's Lemma 3. -/

namespace CubeWulffV2

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- At an interior differentiability point, local coarea bounds the distributional
perimeter by the derivative of the volume. In particular the perimeter is finite. -/
theorem parallelPerimeter_le_radius_deriv_of_coarea {n : ℕ} (hn : 0 < n)
    (hco : CubeParallelCoareaLaw n) {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    {u r : ℝ} (hu : u ∈ Ioo 0 r) (hfin : volume (parallelSet n E r) ≠ ⊤)
    (hd : DifferentiableAt ℝ (parallelVolumeRadius n E) u) :
    HasFinitePerimeter (parallelSet n E u) ∧ perimeter (parallelSet n E u) ≤
      n * parallelVolumeRadius n E u ^ (n - 1) * deriv (parallelVolumeRadius n E) u := by
  let a := parallelVolumeRadius n E
  let d := (n : ℝ) * a u ^ (n - 1) * deriv a u
  have hV : HasDerivAt (fun y => (volume (parallelSet n E y)).toReal) d u := by
    simpa only [a, d, parallelVolumeRadius_pow hn] using hd.hasDerivAt.fun_pow n
  have hP : perimeterENN (parallelSet n E u) ≤ ENNReal.ofReal d := by
    apply CoareaSlope.le_ofReal_deriv_of_lowerBounds hV
      (fun _ _ hb => eventually_le_parallelPerimeterENN_of_continuousAt hn hu.1 hu.2 hfin
        hd.continuousAt hb)
    intro b hb
    filter_upwards [Ioo_mem_nhdsGT hu.2] with v hv
    exact parallelSet_volume_slope hco hE hu.1.le hv.1
      (ne_top_of_le_ne_top hfin (measure_mono (parallelSet_mono n E (hu.1.trans hv.1).le hv.2.le))) hb
  have hda : 0 ≤ deriv a u := by
    have h := (monotoneOn_parallelVolumeRadius hfin).derivWithin_nonneg (x := u)
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)] at h
  have ha : 0 ≤ a u := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hd0 : 0 ≤ d := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _)) hda
  have hmeas : MeasurableSet (parallelSet n E u) := by
    rw [parallelSet_of_pos n E hu.1]
    exact (isOpen_cubeExpansion n E u).measurableSet
  refine ⟨⟨hmeas.nullMeasurableSet, hP.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP).trans_eq (ENNReal.toReal_ofReal hd0)

/-- Equation (43) at almost every radius, assuming the cube coarea inequality.
The set at radius zero is the chosen unit-volume representative. -/
theorem ae_parallelRadiusExcess_deriv_ge_of_coarea_coefficient {n : ℕ} (hn : 0 < n)
    (hco : CubeParallelCoareaLaw n) {κ : ℝ} (hκ : ScaledStabilityCoefficient n κ)
    {E : Set (Space n)} (hE : NullMeasurableSet E volume) (hu : volume E = 1)
    {r : ℝ} (hfin : volume (parallelSet n E r) ≠ ⊤) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 r),
      let F := parallelSet n E u
      let a := parallelVolumeRadius n E u
      HasFinitePerimeter F ∧
        κ * alpha n (dilateSet a⁻¹ F) ^ 2 ≤
          perimeter F / (n * a ^ (n - 1)) - 1 ∧
        perimeter F / (n * a ^ (n - 1)) - 1 ≤ deriv (parallelRadiusExcess n E) u := by
  filter_upwards [ae_differentiableAt_parallelVolumeRadius hfin, ae_restrict_mem measurableSet_Ioo]
    with u hdiff hmem
  let F := parallelSet n E u
  let a := parallelVolumeRadius n E u
  have hFu : volume F ≠ ⊤ := ne_top_of_le_ne_top hfin
    (measure_mono (parallelSet_mono n E hmem.1.le hmem.2.le))
  have hgr := parallelVolumeRadius_growth hn hE (by simp [hu]) (le_refl 0) hmem.1 hFu
  have ha : 0 < a := by
    have hzero : parallelVolumeRadius n E 0 = 1 := by simp [parallelVolumeRadius, hu]
    rw [hzero, sub_zero] at hgr
    exact (by linarith [hmem.1] : 0 < 1 + u).trans_le hgr
  have hv : volume F = ENNReal.ofReal a ^ n := by
    rw [← ENNReal.ofReal_pow ha.le, parallelVolumeRadius_pow hn, ENNReal.ofReal_toReal hFu]
  obtain ⟨hP, hle⟩ := parallelPerimeter_le_radius_deriv_of_coarea hn hco hE hmem hfin hdiff
  have hs := hκ F hP a ha hv
  have hscale := cubeMismatch_dilateSet (inv_pos.mpr ha) F a
  rw [inv_mul_cancel₀ ha.ne', cubeMismatch_one, inv_pow, ← div_eq_inv_mul] at hscale
  have hder := ((hdiff.hasDerivAt.sub_const 1).sub (hasDerivAt_id u)).deriv
  change deriv (parallelRadiusExcess n E) u = deriv (parallelVolumeRadius n E) u - 1 at hder
  refine ⟨hP, ?_, ?_⟩
  · change κ * alpha n (dilateSet a⁻¹ F) ^ 2 ≤ _
    rw [hscale]
    exact hs
  · rw [hder]
    apply sub_le_sub_right
    apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) (pow_pos ha _))).2
    simpa only [mul_comm (deriv (parallelVolumeRadius n E) u)] using hle

/-- The derivative bound (43) with the coefficient supplied by Theorem 1. -/
theorem ae_parallelRadiusExcess_deriv_ge_of_coarea {n : ℕ} (hn : 2 ≤ n)
    (hco : CubeParallelCoareaLaw n) {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hu : volume E = 1) {r : ℝ} (hfin : volume (parallelSet n E r) ≠ ⊤) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 r),
      let F := parallelSet n E u
      let a := parallelVolumeRadius n E u
      HasFinitePerimeter F ∧
        (alpha n (dilateSet a⁻¹ F)) ^ 2 / (4 * (n : ℝ) ^ 2) ≤
          perimeter F / (n * a ^ (n - 1)) - 1 ∧
        perimeter F / (n * a ^ (n - 1)) - 1 ≤ deriv (parallelRadiusExcess n E) u := by
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
    ae_parallelRadiusExcess_deriv_ge_of_coarea_coefficient (by omega : 0 < n)
      hco (scaledStabilityCoefficient_default hn) hE hu hfin

end CubeWulffV2
