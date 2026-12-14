module

public import CubeWulff.PrismGeometry
public import CubeWulff.GridDistance

@[expose] public section

/-! Actual prism resizing and the common-base comparison in the gluing proof. -/

namespace CubeWulff
open MeasureTheory Set
open scoped symmDiff

theorem measurableSet_prism {m : ℕ} {R : Set (Space m)}
    (hR : MeasurableSet R) (a b : ℝ) : MeasurableSet (prism m R a b) := by
  have hv : Measurable (fun x : Space (m + 1) => x (Fin.last m)) := measurable_pi_apply _
  have hb : Measurable (fun x : Space (m + 1) => (fun i : Fin m => x i.castSucc)) := by
    fun_prop
  exact (measurableSet_Ioo.preimage hv).inter (hR.preimage hb)

theorem volume_prism_ne_top {m : ℕ} {R : Set (Space m)}
    (hR : NullMeasurableSet R volume) (hfin : volume R ≠ ⊤) (a b : ℝ) :
    volume (prism m R a b) ≠ ⊤ := by
  rw [volume_prism m R a b hR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

theorem volume_prism_real {m : ℕ} {R : Set (Space m)}
    (hR : NullMeasurableSet R volume) {a b : ℝ} (hab : a ≤ b) :
    (volume (prism m R a b)).toReal = (b - a) * (volume R).toReal := by
  rw [volume_prism m R a b hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem prism_mono_upper {m : ℕ} (R : Set (Space m)) (a : ℝ)
    {b c : ℝ} (hbc : b ≤ c) : prism m R a b ⊆ prism m R a c := by
  rintro x ⟨⟨ha, hb⟩, hx⟩
  exact ⟨⟨ha, hb.trans_le hbc⟩, hx⟩

/-- Resizing an interval with a fixed left endpoint has exactly the volume cost. -/
theorem volume_prism_resize {m : ℕ} {R : Set (Space m)}
    (hR : MeasurableSet R) (hfin : volume R ≠ ⊤)
    {a b c : ℝ} (hab : a ≤ b) (hac : a ≤ c) :
    (volume (prism m R a b ∆ prism m R a c)).toReal =
      |b - c| * (volume R).toReal := by
  have hordered {b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
      (volume (prism m R a b ∆ prism m R a c)).toReal =
        (c - b) * (volume R).toReal := by
    rw [symmDiff_of_le (prism_mono_upper R a hbc)]
    have hd := measureReal_sdiff (μ := volume) (prism_mono_upper R a hbc)
      (measurableSet_prism hR a b) (volume_prism_ne_top hR.nullMeasurableSet hfin a c)
    simp only [Measure.real] at hd
    rw [hd, volume_prism_real hR.nullMeasurableSet (hab.trans hbc),
      volume_prism_real hR.nullMeasurableSet hab]
    ring
  rcases le_total b c with hbc | hcb
  · rw [hordered hab hbc, abs_of_nonpos (sub_nonpos.mpr hbc)]
    ring
  · rw [symmDiff_comm, hordered hac hcb, abs_of_nonneg (sub_nonneg.mpr hcb)]

/-- A common vertical translation does not change prism asymmetry. -/
theorem alpha_prism_shift {m : ℕ} (R : Set (Space m)) (a h : ℝ) :
    alpha (m + 1) (prism m R a (a + h)) =
      alpha (m + 1) (prism m R 0 h) := by
  have heq : prism m R a (a + h) =
      translateSet (prism m R 0 h) (Fin.snoc (fun _ => 0) a) := by
    ext x
    simp only [prism, translateSet, Set.mem_ofPred_eq, Set.mem_preimage,
      Pi.sub_apply, Fin.snoc_last, Fin.snoc_castSucc, sub_zero, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [heq, alpha_translateSet]

/-- Unit prisms with the same lower endpoint: the shorter interval uses the
larger base. This exact inequality preserves coefficient one in the gluing energy. -/
theorem unit_prism_distance_le {m : ℕ} {R S : Set (Space m)}
    (hR : MeasurableSet R) (hS : MeasurableSet S)
    (hRfin : volume R ≠ ⊤) (hSfin : volume S ≠ ⊤)
    {M p σ : ℝ} (hM : 0 < M) (hp : 0 < p) (hpM : p ≤ M)
    (hvolS : (volume S).toReal = p)
    (hd : (volume (R ∆ S)).toReal ≤ M - p + 2 * σ) :
    (volume (prism m R 0 M⁻¹ ∆ prism m S 0 p⁻¹)).toReal ≤
      2 * (M - p + σ) / M := by
  have ht := measureReal_symmDiff_le (μ := volume)
    (s := prism m R 0 M⁻¹) (t := prism m S 0 M⁻¹) (prism m S 0 p⁻¹)
    (volume_prism_ne_top hR.nullMeasurableSet hRfin _ _)
    (volume_prism_ne_top hS.nullMeasurableSet hSfin _ _)
  simp only [Measure.real] at ht
  rw [volume_prism_symmDiff m R S 0 M⁻¹ hR.nullMeasurableSet hS.nullMeasurableSet,
    ENNReal.toReal_mul, sub_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le),
    volume_prism_resize hS hSfin (inv_nonneg.mpr hM.le) (inv_nonneg.mpr hp.le),
    hvolS, abs_of_nonpos (sub_nonpos.mpr ((inv_le_inv₀ hM hp).mpr hpM))] at ht
  have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hM.le)
  have hid : M⁻¹ * (M - p + 2 * σ) + -(M⁻¹ - p⁻¹) * p =
      2 * (M - p + σ) / M := by
    field_simp
    ring
  linarith

end CubeWulff
