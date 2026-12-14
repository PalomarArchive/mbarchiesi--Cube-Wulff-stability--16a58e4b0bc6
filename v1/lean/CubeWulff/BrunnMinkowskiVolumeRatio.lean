module

public import CubeWulff.TheoremTwo
public import CubeWulff.ConcentrationInterpolation
public import CubeWulff.TranslationGeometry

@[expose] public section

/-! Volume-ratio form of quantitative Brunn–Minkowski with a cube summand. -/

namespace CubeWulff

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

/-- Side length of the cube having the same volume as a finite-volume set. -/
noncomputable def volumeSide (n : ℕ) (K : Set (Space n)) : ℝ :=
  (volume K).toReal ^ ((1 : ℝ) / n)

/-- The relative asymmetry with respect to a cube, of any positive side length
and center. Scaling the reference cube to equal volume fixes its side length,
and the infimum over translations ranges over all centers. -/
noncomputable def cubeRelativeAsymmetry (n : ℕ) (K : Set (Space n)) : ℝ :=
  cubeMismatch n K (volumeSide n K) / (volume K).toReal

/-- The ratio of the volume of the first summand to the volume of the second. -/
noncomputable def summandVolumeRatio {n : ℕ} (K L : Set (Space n)) : ℝ :=
  (volume K).toReal / (volume L).toReal

theorem volumeSide_pow {n : ℕ} (hn : 0 < n) (K : Set (Space n)) :
    volumeSide n K ^ n = (volume K).toReal := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [volumeSide, ← Real.rpow_mul_natCast ENNReal.toReal_nonneg, one_div,
    inv_mul_cancel₀ hnR, Real.rpow_one]

theorem volumeSide_pos {n : ℕ} {K : Set (Space n)} (hK₀ : volume K ≠ 0)
    (hKtop : volume K ≠ ⊤) : 0 < volumeSide n K :=
  Real.rpow_pos_of_pos (ENNReal.toReal_pos hK₀ hKtop) _

private theorem real_pow_root {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ n) ^ ((1 : ℝ) / n) = a := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.rpow_natCast_mul ha, one_div, mul_inv_cancel₀ hnR, Real.rpow_one]

theorem volumeSide_scaledCube {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (z : Space n) : volumeSide n (scaledCube n a z) = a := by
  rw [volumeSide, volume_scaledCube_real n ha, real_pow_root hn ha]

/-- For an equal-volume rescaling of the reference cube, the usual relative
asymmetry is the normalized cube mismatch. The rescaled cube still ranges over
all centers. -/
theorem cubeRelativeAsymmetry_eq_match_cube {n : ℕ}
    (K : Set (Space n)) {a : ℝ} (ha : 0 < a) (z : Space n) :
    cubeRelativeAsymmetry n K =
      sInf (Set.range fun w : Space n =>
        (volume (K ∆ translateSet
          (dilateSet (volumeSide n K / a) (scaledCube n a z)) w)).toReal) /
        (volume K).toReal := by
  by_cases hK : 0 < (volume K).toReal
  · have hc : 0 < volumeSide n K / a :=
      div_pos (Real.rpow_pos_of_pos hK _) ha
    have hside : volumeSide n K / a * a = volumeSide n K := div_mul_cancel₀ _ ha.ne'
    have htranslate (b : ℝ) (u v : Space n) :
        translateSet (scaledCube n b u) v = scaledCube n b (u + v) := by
      ext x
      simp only [translateSet, Set.mem_preimage, scaledCube, Set.mem_pi, Set.mem_univ,
        forall_const, Set.mem_Ioo, Pi.sub_apply, Pi.add_apply]
      exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [cubeRelativeAsymmetry, cubeMismatch, dilateSet_scaledCube hc, hside]
    simp_rw [htranslate]
    congr 2
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w - (fun i => volumeSide n K / a * z i), ?_⟩
      dsimp
      rw [add_comm _ (w - _), sub_add_cancel]
    · rintro ⟨w, rfl⟩
      exact ⟨_, rfl⟩
  · have hz : (volume K).toReal = 0 :=
      le_antisymm (le_of_not_gt hK) ENNReal.toReal_nonneg
    simp [cubeRelativeAsymmetry, hz]

/-- Dividing by the volume of the arbitrary summand cancels its dilation. -/
theorem cubeRelativeAsymmetry_dilate_unit {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} (hE : volume E = 1) {a : ℝ} (ha : 0 < a) :
    cubeRelativeAsymmetry n (a • E) = alpha n E := by
  rw [← dilateSet_eq_smul ha]
  have hvol : (volume (dilateSet a E)).toReal = a ^ n := by
    rw [volume_dilateSet_real ha, hE, ENNReal.toReal_one, mul_one]
  have hm := cubeMismatch_dilateSet ha E 1
  rw [mul_one, cubeMismatch_one] at hm
  rw [cubeRelativeAsymmetry, volumeSide, hvol, real_pow_root hn ha.le, hm]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')

/-- The ratio of volumes of a set of side parameter `a` and a cube of side
`b` is the `n`th power of `a / b`. -/
theorem summandVolumeRatio_scaledCube {n : ℕ} (hn : 0 < n) (K : Set (Space n))
    {b : ℝ} (hb : 0 ≤ b) (z : Space n) :
    summandVolumeRatio K (scaledCube n b z) = (volumeSide n K / b) ^ n := by
  rw [summandVolumeRatio, volume_scaledCube_real n hb, div_pow, volumeSide_pow hn]

/-- The scale-invariant weighting of the normalized estimate. -/
theorem interpolationWeight_volumeRatio {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    let s := (1 - t) / t
    t * (1 - t) = s / (1 + s) ^ 2 ∧
      (1 / 4 : ℝ) * min s s⁻¹ ≤ s / (1 + s) ^ 2 := by
  dsimp
  let s := (1 - t) / t
  have hs : 0 < s := div_pos (sub_pos.mpr ht₁) ht
  have hs₁ : 1 + s = t⁻¹ := by dsimp [s]; field_simp; ring
  constructor
  · change _ = s / (1 + s) ^ 2
    rw [hs₁]
    dsimp [s]
    field_simp
  · change (1 / 4 : ℝ) * min s s⁻¹ ≤ s / (1 + s) ^ 2
    apply (le_div_iff₀ (by positivity)).mpr
    by_cases h : s ≤ 1
    · have hab : (1 + s) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (s - 1), mul_nonneg hs.le (sub_nonneg.mpr h)]
      calc
        _ ≤ ((1 / 4 : ℝ) * s) * (1 + s) ^ 2 := by gcongr; exact min_le_left _ _
        _ ≤ ((1 / 4 : ℝ) * s) * 4 := by gcongr
        _ = s := by ring
    · have h' : 1 ≤ s := le_of_not_ge h
      have hab : (1 + s) ^ 2 ≤ 4 * s ^ 2 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h')]
      calc
        _ ≤ ((1 / 4 : ℝ) * s⁻¹) * (1 + s) ^ 2 := by gcongr; exact min_le_right _ _
        _ ≤ ((1 / 4 : ℝ) * s⁻¹) * (4 * s ^ 2) := by gcongr
        _ = s := by field_simp

private theorem volumeRoot_dilateSet {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (K : Set (Space n)) :
    volume (dilateSet c K) ^ ((1 : ℝ) / n) =
      ENNReal.ofReal c * volume K ^ ((1 : ℝ) / n) := by
  have hq : 0 ≤ (1 : ℝ) / n := by positivity
  rw [volume_dilateSet hc, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hc.le n) hq, real_pow_root hn hc.le]

private theorem max_ratio_root {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    (max (s ^ n) (s ^ n)⁻¹) ^ ((1 : ℝ) / n) = max s s⁻¹ := by
  have hs' : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  rw [← inv_pow]
  by_cases h : s ≤ s⁻¹
  · rw [max_eq_right (pow_le_pow_left₀ hs.le h n), max_eq_right h, real_pow_root hn hs']
  · have h' := le_of_not_ge h
    rw [max_eq_left (pow_le_pow_left₀ hs' h' n), max_eq_left h', real_pow_root hn hs.le]

private theorem min_ratio_eq_inv_max (s : ℝ) :
    min s s⁻¹ = (max s s⁻¹)⁻¹ := by
  rcases le_total s s⁻¹ with h | h
  · rw [min_eq_left h, max_eq_right h, inv_inv]
  · rw [min_eq_right h, max_eq_left h]

/-- In the normalized pair the root-volume sum is 1 and the root of its
volume ratio is (1 - t) / t. -/
theorem normalizedSummandVolumeRatio {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} (hE : volume E = 1) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    volumeSide n ((1 - t) • E) + volumeSide n (t • cube n) = 1 ∧
      (summandVolumeRatio ((1 - t) • E) (t • cube n)) ^ ((1 : ℝ) / n) =
        (1 - t) / t := by
  have ha : 0 < 1 - t := sub_pos.mpr ht₁
  have hside : volumeSide n ((1 - t) • E) = 1 - t := by
    rw [← dilateSet_eq_smul ha, volumeSide, volume_dilateSet_real ha, hE,
      ENNReal.toReal_one, mul_one, real_pow_root hn ha.le]
  rw [← scaledCube_zero_eq_smul ht, volumeSide_scaledCube hn ht.le, hside,
    summandVolumeRatio_scaledCube hn _ ht.le, hside, real_pow_root hn (div_nonneg ha.le ht.le)]
  exact ⟨by ring, rfl⟩

/-- The normalized Brunn–Minkowski deficit estimate with coefficient 1152. -/
theorem brunnMinkowskiNormalized_volumeRatio_of_theoremTwo
    (h : TheoremTwo) {n : ℕ} (hn : 2 ≤ n) {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hu : volume E = 1)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    let K := (1 - t) • E
    let L := t • cube n
    let s := (summandVolumeRatio K L) ^ ((1 : ℝ) / n)
    ENNReal.ofReal (cubeRelativeAsymmetry n K ^ 2 / (1152 * (n : ℝ) ^ 2) *
      (s / (1 + s) ^ 2)) ≤ volume (K + L) ^ ((1 : ℝ) / n) - 1 := by
  dsimp
  have hn' : 0 < n := by omega
  rw [(normalizedSummandVolumeRatio hn' hu ht ht₁).2,
    ← (interpolationWeight_volumeRatio ht ht₁).1,
    cubeRelativeAsymmetry_dilate_unit hn' hu (sub_pos.mpr ht₁)]
  apply (by norm_num : AddLECancellable (1 : ℝ≥0∞)).le_tsub_of_add_le_left
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  convert h n hn E hE hu t ht ht₁ using 2; ring

private theorem translateSet_scaledCube_zero_add {n : ℕ} (K : Set (Space n))
    (b : ℝ) (z : Space n) :
    translateSet (K + scaledCube n b 0) z = K + scaledCube n b z := by
  have ht (x : Space n) : x - z ∈ scaledCube n b 0 ↔ x ∈ scaledCube n b z := by
    simp only [scaledCube, mem_pi, mem_univ, forall_const, mem_Ioo, Pi.sub_apply, Pi.zero_apply,
      zero_sub, zero_add]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  ext x
  change x - z ∈ K + scaledCube n b 0 ↔ _
  constructor
  · rintro ⟨k, hk, q, hq, hx⟩
    change k + q = x - z at hx
    refine ⟨k, hk, q + z, (ht _).1 (by simpa using hq), ?_⟩
    change k + (q + z) = x
    rw [← add_assoc, hx, sub_add_cancel]
  · rintro ⟨k, hk, q, hq, rfl⟩
    exact ⟨k, hk, q - z, (ht _).2 hq, (add_sub_assoc _ _ _).symm⟩

/-- Homogeneous volume-ratio form for a positive-side open cube, with constants
4608 * n² and both summand volumes finite and positive. The Minkowski sum
may have infinite volume. -/
theorem brunnMinkowskiVolumeRatio_of_theoremTwo (h : TheoremTwo)
    {n : ℕ} (hn : 2 ≤ n) {K : Set (Space n)}
    (hK : NullMeasurableSet K volume) (hK₀ : volume K ≠ 0) (hKtop : volume K ≠ ⊤)
    {b : ℝ} (hb : 0 < b) (z : Space n) :
    let L := scaledCube n b z
    let σ := summandVolumeRatio K L
    ENNReal.ofReal ((volumeSide n K + volumeSide n L) *
      (1 + cubeRelativeAsymmetry n K ^ 2 / (4608 * (n : ℝ) ^ 2 *
        (max σ σ⁻¹) ^ ((1 : ℝ) / n)))) ≤ volume (K + L) ^ ((1 : ℝ) / n) := by
  dsimp
  have hn' : 0 < n := by omega
  set a := volumeSide n K with ha
  have ha₀ : 0 < a := volumeSide_pos hK₀ hKtop
  have hav : a ^ n = (volume K).toReal := volumeSide_pow hn' K
  let d := a + b
  have hd : 0 < d := add_pos ha₀ hb
  let t := b / d
  have ht : 0 < t := div_pos hb hd
  have ht₁ : t < 1 := (div_lt_one hd).2 (by dsimp [d]; linarith)
  have hw : 1 - t = a / d := by dsimp [t, d]; field_simp; ring
  have hda : d * (1 - t) = a := by rw [hw, mul_div_cancel₀ _ hd.ne']
  have hdb : d * t = b := mul_div_cancel₀ _ hd.ne'
  let E := dilateSet a⁻¹ K
  have hE : NullMeasurableSet E volume := by
    have hpre := hK.preimage (Measure.quasiMeasurePreserving_smul
      (volume : Measure (Space n)) ha₀.ne')
    simpa [E, dilateSet, Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using hpre
  have hu : volume E = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [show E = dilateSet a⁻¹ K from rfl, volume_dilateSet_real (inv_pos.mpr ha₀), inv_pow, ← hav,
      inv_mul_cancel₀ (pow_ne_zero _ ha₀.ne')]
  have hA : alpha n E = cubeRelativeAsymmetry n K := by
    have hm := cubeMismatch_dilateSet (inv_pos.mpr ha₀) K a
    rw [inv_mul_cancel₀ ha₀.ne', cubeMismatch_one] at hm
    rw [show E = dilateSet a⁻¹ K from rfl, hm, cubeRelativeAsymmetry, ← ha, ← hav, inv_pow, div_eq_mul_inv, mul_comm]
  have hs : (1 - t) / t = a / b := by rw [hw]; dsimp [t]; field_simp
  have hmin := (interpolationWeight_volumeRatio ht ht₁).2
  rw [← (interpolationWeight_volumeRatio ht ht₁).1, hs,
    min_ratio_eq_inv_max] at hmin
  have hbound : cubeRelativeAsymmetry n K ^ 2 /
        (4608 * (n : ℝ) ^ 2 * (max (a / b) (a / b)⁻¹)) ≤
      t * (1 - t) * alpha n E ^ 2 / (1152 * (n : ℝ) ^ 2) := by
    rw [hA]
    calc
      _ = ((1 / 4 : ℝ) * (max (a / b) (a / b)⁻¹)⁻¹) *
          (cubeRelativeAsymmetry n K ^ 2 / (1152 * (n : ℝ) ^ 2)) := by
        rw [div_eq_mul_inv _ (4608 * _ * _), mul_inv, show (4608 : ℝ) = 4 * 1152 by norm_num,
          mul_inv, mul_inv, div_eq_mul_inv]
        ring
      _ ≤ _ := by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hmin (by positivity)
  have hsum : dilateSet d ((1 - t) • E + t • cube n) = K + scaledCube n b 0 := by
    rw [dilateSet_eq_smul hd, smul_add, smul_smul, smul_smul, hda, hdb,
      ← scaledCube_zero_eq_smul hb, show E = dilateSet a⁻¹ K from rfl, dilateSet_eq_smul (inv_pos.mpr ha₀),
      smul_inv_smul₀ ha₀.ne']
  have hscale := mul_le_mul_of_nonneg_left (h n hn E hE hu t ht ht₁)
    (zero_le (a := ENNReal.ofReal d))
  have hvs : volume (K + scaledCube n b z) = volume (K + scaledCube n b 0) := by
    rw [← translateSet_scaledCube_zero_add K b z, volume_translateSet]
  rw [← volumeRoot_dilateSet hn' hd, hsum, ← hvs, ← ENNReal.ofReal_mul hd.le] at hscale
  rw [volumeSide_scaledCube hn' hb.le, summandVolumeRatio_scaledCube hn' K hb.le,
    ← ha, max_ratio_root hn' (div_pos ha₀ hb)]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add_right hbound 1) hd.le)).trans hscale

/-- The extended nonnegative relative Brunn–Minkowski deficit for finite
positive-volume summands. -/
noncomputable def relativeBrunnMinkowskiDeficit {n : ℕ} (K L : Set (Space n)) : ℝ≥0∞ :=
  volume (K + L) ^ ((1 : ℝ) / n) / ENNReal.ofReal (volumeSide n K + volumeSide n L) - 1

/-- The homogeneous estimate expressed in terms of the relative
Brunn–Minkowski deficit. -/
theorem relativeBrunnMinkowskiDeficit_volumeRatio_of_theoremTwo (h : TheoremTwo)
    {n : ℕ} (hn : 2 ≤ n) {K : Set (Space n)}
    (hK : NullMeasurableSet K volume) (hK₀ : volume K ≠ 0) (hKtop : volume K ≠ ⊤)
    {b : ℝ} (hb : 0 < b) (z : Space n) :
    let L := scaledCube n b z
    let σ := summandVolumeRatio K L
    ENNReal.ofReal (cubeRelativeAsymmetry n K ^ 2 / (4608 * (n : ℝ) ^ 2 *
        (max σ σ⁻¹) ^ ((1 : ℝ) / n))) ≤ relativeBrunnMinkowskiDeficit K L := by
  dsimp only
  have hd : 0 < volumeSide n K + volumeSide n (scaledCube n b z) := by
    rw [volumeSide_scaledCube (by omega : 0 < n) hb.le]
    exact add_pos (volumeSide_pos hK₀ hKtop) hb
  unfold relativeBrunnMinkowskiDeficit
  apply (by norm_num : AddLECancellable (1 : ℝ≥0∞)).le_tsub_of_add_le_left
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).2
  let σ := summandVolumeRatio K (scaledCube n b z)
  let δ := cubeRelativeAsymmetry n K ^ 2 /
    (4608 * (n : ℝ) ^ 2 * (max σ σ⁻¹) ^ ((1 : ℝ) / n))
  have hσ : 0 < σ := by
    dsimp [σ, summandVolumeRatio]
    rw [volume_scaledCube_real n hb.le]
    exact div_pos (ENNReal.toReal_pos hK₀ hKtop) (pow_pos hb n)
  have hmax : 0 < max σ σ⁻¹ := hσ.trans_le (le_max_left _ _)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  change (1 + ENNReal.ofReal δ) * _ ≤ _
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hδ,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]
  exact brunnMinkowskiVolumeRatio_of_theoremTwo h hn hK hK₀ hKtop hb z

end CubeWulff
