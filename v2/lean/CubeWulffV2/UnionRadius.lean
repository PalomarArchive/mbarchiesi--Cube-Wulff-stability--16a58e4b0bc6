module

public import CubeWulffV2.ParallelCube
public import CubeWulffV2.CubeBrunnMinkowski
public import CubeWulffV2.SetScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The union bound for the volume radius of a cube expansion. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

private theorem volume_union_eq_add_half_symmDiff {n : ℕ} {G B : Set (Space n)}
    (hG : NullMeasurableSet G volume) (hB : NullMeasurableSet B volume)
    (hGfin : volume G ≠ ⊤) (hBfin : volume B ≠ ⊤) (hv : volume.real G = volume.real B) :
    volume.real (G ∪ B) = volume.real G + (volume (G ∆ B)).toReal / 2 := by
  have hsum := measureReal_union_add_inter₀ hB hGfin hBfin
  have hdiff := symmDiff_real_formula hG hB hGfin hBfin
  change _ = volume.real G + volume.real B - 2 * volume.real (G ∩ B) at hdiff
  linarith

/-- The cube expansion of the union is contained in the union of the expanded original set
and the concentric cube of side length `a ≥ 1 + ρ`. -/
theorem cubeExpansion_union_subset {n : ℕ} (E : Set (Space n)) (z : Space n)
    {ρ a : ℝ} (hρ : 0 < ρ) (ha : 1 + ρ ≤ a) :
    cubeExpansion n (E ∪ scaledCube n 1 z) ρ ⊆
      cubeExpansion n E ρ ∪ scaledCube n a z := by
  change (E ∪ scaledCube n 1 z) + scaledCube n ρ 0 ⊆ _
  rw [Set.union_add, scaledCube_add_scaledCube n (by norm_num : (0 : ℝ) < 1) hρ z 0, add_zero]
  exact Set.union_subset_union Subset.rfl (scaledCube_mono n ha z)

/-- The union-radius estimate for a unit-volume Lebesgue-measurable representative. -/
theorem union_radius {n : ℕ} (hn : 0 < n) {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hu : volume E = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hfin : volume (cubeExpansion n E ρ) ≠ ⊤) :
    let F := cubeExpansion n E ρ
    let a := (volume F).toReal ^ ((1 : ℝ) / n)
    ρ + (1 + alpha n E / 2) ^ ((1 : ℝ) / n) ≤
      a * (1 + alpha n (dilateSet a⁻¹ F) / 2) ^ ((1 : ℝ) / n) := by
  intro F a
  let q : ℝ := 1 / n
  let L := ρ + (1 + alpha n E / 2) ^ q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hbase : 0 ≤ 1 + alpha n E / 2 := by linarith [alpha_nonneg n E]
  have hL : 0 ≤ L := add_nonneg hρ.le (Real.rpow_nonneg hbase _)
  have hEfin : volume E ≠ ⊤ := by simp [hu]
  have hF : MeasurableSet F := (isOpen_cubeExpansion n E ρ).measurableSet
  have hFmin := volume_add_scaledCube_real_rpow_lowerBound hn hE hEfin (by simp [hu]) hρ hfin
  change (volume E).toReal ^ q + ρ ≤ a at hFmin
  rw [hu, ENNReal.toReal_one, Real.one_rpow] at hFmin
  have ha : 0 < a := by linarith
  have haV : a ^ n = volume.real F := by
    change ((volume F).toReal ^ (1 / (n : ℝ))) ^ n = (volume F).toReal
    rw [one_div, Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn.ne']
  have hpoint (z : Space n) :
      L ≤ (a ^ n + (volume (F ∆ scaledCube n a z)).toReal / 2) ^ q := by
    let B := scaledCube n 1 z
    let C := scaledCube n a z
    let G := E ∪ B
    let H := F ∪ C
    have hB := measurableSet_scaledCube n 1 z
    have hC := measurableSet_scaledCube n a z
    have hBfin := volume_scaledCube_ne_top n 1 z
    have hCfin := volume_scaledCube_ne_top n a z
    have hGfin : volume G ≠ ⊤ := measure_union_ne_top hEfin hBfin
    have hHfin : volume H ≠ ⊤ := measure_union_ne_top hfin hCfin
    have hGvol : 1 ≤ volume G := by
      rw [← hu]
      exact measure_mono Set.subset_union_left
    have hsub : cubeExpansion n G ρ ⊆ H := cubeExpansion_union_subset E z hρ hFmin
    have hGρfin : volume (cubeExpansion n G ρ) ≠ ⊤ := measure_ne_top_of_subset hsub hHfin
    have hbm := volume_add_scaledCube_real_rpow_lowerBound hn (hE.union hB.nullMeasurableSet)
      hGfin (ne_of_gt (zero_lt_one.trans_le hGvol)) hρ hGρfin
    change volume.real G ^ q + ρ ≤ volume.real (cubeExpansion n G ρ) ^ q at hbm
    have hGunion : volume.real G = 1 + (volume (E ∆ B)).toReal / 2 := by
      have hv : volume.real E = volume.real B := by
        simp [Measure.real, hu, B, volume_scaledCube]
      simpa [Measure.real, hu, G] using
        volume_union_eq_add_half_symmDiff hE hB.nullMeasurableSet hEfin hBfin hv
    have hHunion : volume.real H = a ^ n + (volume (F ∆ C)).toReal / 2 := by
      have hv : volume.real F = volume.real C := by
        rw [← haV]
        exact (volume_scaledCube_real n ha.le z).symm
      rw [volume_union_eq_add_half_symmDiff hF.nullMeasurableSet hC.nullMeasurableSet hfin hCfin hv,
        ← haV]
    have hα : alpha n E ≤ (volume (E ∆ B)).toReal := by
      simpa only [cubeMismatch_one, B] using cubeMismatch_le_candidate n E 1 z
    have hroots : (1 + alpha n E / 2) ^ q ≤ (1 + (volume (E ∆ B)).toReal / 2) ^ q :=
      Real.rpow_le_rpow hbase (by linarith) hq
    calc L ≤ volume.real G ^ q + ρ := by
          change ρ + (1 + alpha n E / 2) ^ q ≤ _
          rw [hGunion, add_comm ρ]
          exact add_le_add hroots le_rfl
      _ ≤ volume.real (cubeExpansion n G ρ) ^ q := hbm
      _ ≤ volume.real H ^ q :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (measureReal_mono hsub hHfin) hq
      _ = _ := by rw [hHunion]
  have hinf : 2 * (L ^ n - a ^ n) ≤ cubeMismatch n F a := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    have hpow := pow_le_pow_left₀ hL (hpoint z) n
    rw [show q = (n : ℝ)⁻¹ by simp [q, one_div],
      Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at hpow
    linarith
  have hraw : L ≤ (a ^ n + cubeMismatch n F a / 2) ^ q := by
    calc L = (L ^ n) ^ q := by
          change L = (L ^ n) ^ (1 / (n : ℝ))
          rw [one_div, Real.pow_rpow_inv_natCast hL hn.ne']
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hL _) (by linarith) hq
  have hscale := cubeMismatch_dilateSet (inv_pos.mpr ha) F a
  rw [inv_mul_cancel₀ ha.ne', cubeMismatch_one, inv_pow] at hscale
  have hnorm : cubeMismatch n F a = a ^ n * alpha n (dilateSet a⁻¹ F) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  change L ≤ a * (1 + alpha n (dilateSet a⁻¹ F) / 2) ^ q
  rw [hnorm, show a ^ n + a ^ n * alpha n (dilateSet a⁻¹ F) / 2 =
    a ^ n * (1 + alpha n (dilateSet a⁻¹ F) / 2) by ring,
    Real.mul_rpow (pow_nonneg ha.le _) (by linarith [alpha_nonneg n (dilateSet a⁻¹ F)]),
    show q = (n : ℝ)⁻¹ by simp [q, one_div], Real.pow_rpow_inv_natCast ha.le hn.ne'] at hraw
  simpa only [q, one_div] using hraw

end CubeWulffV2
