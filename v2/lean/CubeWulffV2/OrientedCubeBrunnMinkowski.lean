module

public import CubeWulffV2.BrunnMinkowskiVolumeRatio

@[expose] public section

/-! The volume-ratio estimate for a rotated or reflected cube. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

/-- The distance to the equal-volume copy of the second summand, minimized
over translations and normalized by the volume of the first summand. -/
noncomputable def summandRelativeAsymmetry {n : ℕ} (K L : Set (Space n)) : ℝ :=
  sInf (Set.range fun w : Space n =>
    (volume (K ∆ translateSet (dilateSet (volumeSide n K / volumeSide n L) L) w)).toReal) /
    (volume K).toReal

theorem summandRelativeAsymmetry_scaledCube {n : ℕ} (hn : 0 < n)
    (K : Set (Space n)) {b : ℝ} (hb : 0 < b) (z : Space n) :
    summandRelativeAsymmetry K (scaledCube n b z) = cubeRelativeAsymmetry n K := by
  rw [summandRelativeAsymmetry, volumeSide_scaledCube hn hb.le]
  exact (cubeRelativeAsymmetry_eq_match_cube K hb z).symm

private theorem volume_image_of_abs_det_eq_one {n : ℕ} (T : Space n ≃L[ℝ] Space n)
    (hT : |LinearMap.det (T : Space n →ₗ[ℝ] Space n)| = 1) (K : Set (Space n)) :
    volume (T '' K) = volume K := by
  rw [Measure.addHaar_image_continuousLinearEquiv volume T, hT, ENNReal.ofReal_one, one_mul]

private theorem image_translate_dilate {n : ℕ} (T : Space n ≃L[ℝ] Space n)
    {r : ℝ} (hr : 0 < r) (L : Set (Space n)) (z : Space n) :
    T '' translateSet (dilateSet r L) z =
      translateSet (dilateSet r (T '' L)) (T z) := by
  simp_rw [dilateSet_eq_smul hr]
  ext y
  obtain ⟨y, rfl⟩ := T.surjective y
  rw [Set.mem_image_iff_of_inverse T.symm_apply_apply T.apply_symm_apply, T.symm_apply_apply]
  change y - z ∈ r • L ↔ T y - T z ∈ r • (T '' L)
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
    ← map_sub, ← map_smul, Set.mem_image_iff_of_inverse T.symm_apply_apply T.apply_symm_apply,
    T.symm_apply_apply]

private theorem summandRelativeAsymmetry_image {n : ℕ} (T : Space n ≃L[ℝ] Space n)
    (hT : |LinearMap.det (T : Space n →ₗ[ℝ] Space n)| = 1)
    (K L : Set (Space n)) (hr : 0 < volumeSide n K / volumeSide n L) :
    summandRelativeAsymmetry (T '' K) (T '' L) = summandRelativeAsymmetry K L := by
  have hvol := volume_image_of_abs_det_eq_one T hT
  have hside (S : Set (Space n)) : volumeSide n (T '' S) = volumeSide n S := by
    rw [volumeSide, hvol, volumeSide]
  unfold summandRelativeAsymmetry
  rw [hvol, hside, hside]
  congr 2
  have heq (w : Space n) :
      (volume ((T '' K) ∆ translateSet
        (dilateSet (volumeSide n K / volumeSide n L) (T '' L)) (T w))).toReal =
      (volume (K ∆ translateSet
        (dilateSet (volumeSide n K / volumeSide n L) L) w)).toReal := by
    rw [← image_translate_dilate T hr, ← Set.image_symmDiff T.injective, hvol]
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨w, rfl⟩ := T.surjective w
    exact ⟨w, (heq w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨T w, heq w⟩

/-- The homogeneous Brunn–Minkowski deficit bound for the image of a cube
under a volume-preserving linear equivalence, including all rotations and
reflections. The Minkowski sum may have infinite volume. -/
theorem relativeBrunnMinkowskiDeficit_orientedCube_of_theoremTwo (h : TheoremTwo)
    {n : ℕ} (hn : 2 ≤ n) {K : Set (Space n)}
    (hK : NullMeasurableSet K volume) (hK₀ : volume K ≠ 0) (hKtop : volume K ≠ ⊤)
    {b : ℝ} (hb : 0 < b) (z : Space n) (T : Space n ≃L[ℝ] Space n)
    (hT : |LinearMap.det (T : Space n →ₗ[ℝ] Space n)| = 1) :
    let L := T '' scaledCube n b z
    let σ := summandVolumeRatio K L
    ENNReal.ofReal (summandRelativeAsymmetry K L ^ 2 / (256 * (n : ℝ) ^ 2 *
      (max σ σ⁻¹) ^ ((1 : ℝ) / n))) ≤ relativeBrunnMinkowskiDeficit K L := by
  dsimp only
  let K₀ := T ⁻¹' K
  let L₀ := scaledCube n b z
  have himage : T '' K₀ = K := Set.image_preimage_eq K T.surjective
  have hvol := volume_image_of_abs_det_eq_one T hT
  have hKv : volume K = volume K₀ := himage ▸ hvol K₀
  have hdet : LinearMap.det (T : Space n →ₗ[ℝ] Space n) ≠ 0 := by
    intro he
    simp [he] at hT
  have hKpre : NullMeasurableSet K₀ volume := hK.preimage
    (Measure.LinearMap.quasiMeasurePreserving volume (T : Space n →ₗ[ℝ] Space n) hdet)
  have hKpre₀ : volume K₀ ≠ 0 := hKv ▸ hK₀
  have hKpretop : volume K₀ ≠ ⊤ := hKv ▸ hKtop
  have hn' : 0 < n := by omega
  have hr : 0 < volumeSide n K₀ / volumeSide n L₀ := by
    change 0 < volumeSide n K₀ / volumeSide n (scaledCube n b z)
    rw [volumeSide_scaledCube hn' hb.le]
    exact div_pos (volumeSide_pos hKpre₀ hKpretop) hb
  have hA : summandRelativeAsymmetry K (T '' L₀) = cubeRelativeAsymmetry n K₀ := by
    rw [← himage, summandRelativeAsymmetry_image T hT K₀ L₀ hr,
      summandRelativeAsymmetry_scaledCube hn' K₀ hb z]
  have hratio : summandVolumeRatio K (T '' L₀) = summandVolumeRatio K₀ L₀ := by
    rw [summandVolumeRatio, hKv, hvol, summandVolumeRatio]
  have hsum : T '' (K₀ + L₀) = K + T '' L₀ := by
    rw [show T '' (K₀ + L₀) = T '' K₀ + T '' L₀ from Set.image_add T, himage]
  have hdeficit : relativeBrunnMinkowskiDeficit K (T '' L₀) =
      relativeBrunnMinkowskiDeficit K₀ L₀ := by
    unfold relativeBrunnMinkowskiDeficit volumeSide
    rw [← hsum, hvol, hKv, hvol]
  change ENNReal.ofReal (summandRelativeAsymmetry K (T '' L₀) ^ 2 / (256 * (n : ℝ) ^ 2 *
    (max (summandVolumeRatio K (T '' L₀)) (summandVolumeRatio K (T '' L₀))⁻¹) ^
      ((1 : ℝ) / n))) ≤ relativeBrunnMinkowskiDeficit K (T '' L₀)
  rw [hA, hratio, hdeficit]
  exact relativeBrunnMinkowskiDeficit_volumeRatio_of_theoremTwo
    h hn hKpre hKpre₀ hKpretop hb z

end CubeWulffV2
