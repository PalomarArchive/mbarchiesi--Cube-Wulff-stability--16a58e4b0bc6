module

public import CubeWulffV2.TranslationGeometry
public import CubeWulffV2.RecoveryAnalytic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! Indicator identities used to turn tested translations into `L¹` bounds. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

noncomputable def charDiff {n : ℕ} (E F : Set (Space n)) : Space n → ℝ :=
  E.indicator (fun _ => 1) - F.indicator (fun _ => 1)

theorem charDiff_abs_eq_indicator {n : ℕ} (E F : Set (Space n))
    (x : Space n) :
    |charDiff E F x| = (E ∆ F).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hE : x ∈ E <;> by_cases hF : x ∈ F <;>
    simp [charDiff, hE, hF, Set.mem_symmDiff]

theorem charDiff_abs_le_one {n : ℕ} (E F : Set (Space n))
    (x : Space n) : |charDiff E F x| ≤ 1 := by
  rw [charDiff_abs_eq_indicator]
  by_cases h : x ∈ E ∆ F <;> simp [Set.indicator, h]

theorem charDiff_sq_eq_abs {n : ℕ} (E F : Set (Space n))
    (x : Space n) : (charDiff E F x) ^ 2 = |charDiff E F x| := by
  by_cases hE : x ∈ E <;> by_cases hF : x ∈ F <;>
    simp [charDiff, hE, hF]

private theorem integrable_indicator_one_of_null {n : ℕ}
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hfin : volume E < ⊤) :
    Integrable (E.indicator (fun _ => (1 : ℝ))) volume := by
  have hEm : MeasurableSet (toMeasurable volume E) := measurableSet_toMeasurable _ _
  have hEmfin : volume (toMeasurable volume E) < ⊤ := by
    rwa [measure_toMeasurable]
  have hI : Integrable ((toMeasurable volume E).indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hEm).mpr (integrableOn_const hEmfin.ne)
  exact hI.congr (indicator_ae_eq_of_ae_eq_set hE.toMeasurable_ae_eq)

theorem charDiff_integrable {n : ℕ} {E F : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hF : NullMeasurableSet F volume)
    (hEfin : volume E < ⊤) (hFfin : volume F < ⊤) :
    Integrable (charDiff E F) volume :=
  (integrable_indicator_one_of_null hE hEfin).sub
    (integrable_indicator_one_of_null hF hFfin)

theorem integral_charDiff_abs {n : ℕ} {E F : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hF : NullMeasurableSet F volume) :
    (∫ x : Space n, |charDiff E F x| ∂volume) =
      (volume (E ∆ F)).toReal := by
  let S := E ∆ F
  have hS : NullMeasurableSet S volume := hE.symmDiff hF
  have hSm : MeasurableSet (toMeasurable volume S) := measurableSet_toMeasurable _ _
  calc
    (∫ x : Space n, |charDiff E F x| ∂volume) =
        ∫ x : Space n, S.indicator (fun _ => (1 : ℝ)) x ∂volume := by
      congr 1
      funext x
      exact charDiff_abs_eq_indicator E F x
    _ = ∫ x : Space n, (toMeasurable volume S).indicator (fun _ => (1 : ℝ)) x ∂volume :=
      integral_congr_ae (indicator_ae_eq_of_ae_eq_set hS.toMeasurable_ae_eq).symm
    _ = (volume S).toReal := by
      simpa only [Measure.real, measure_toMeasurable, Pi.one_def] using
        (integral_indicator_one (μ := volume) hSm)

private theorem setIntegral_translate_measurable {n : ℕ}
    {E : Set (Space n)} (hE : MeasurableSet E)
    (φ : Space n → ℝ) (v : Space n) :
    (∫ x in translateSet E v, φ x ∂volume) =
      ∫ x in E, φ (x + v) ∂volume := by
  have hEt : MeasurableSet (translateSet E v) := by
    exact hE.preimage (measurable_id.sub_const v)
  calc
    (∫ x in translateSet E v, φ x ∂volume) =
        ∫ x, (translateSet E v).indicator φ x ∂volume :=
      (integral_indicator hEt).symm
    _ = ∫ x, (translateSet E v).indicator φ (x + v) ∂volume :=
      (integral_add_right_eq_self ((translateSet E v).indicator φ) v).symm
    _ = ∫ x, E.indicator (fun y => φ (y + v)) x ∂volume := by
      congr 1
      funext x
      by_cases hx : x ∈ E <;> simp [translateSet, Set.indicator, hx]
    _ = ∫ x in E, φ (x + v) ∂volume := integral_indicator hE

theorem setIntegral_translate {n : ℕ}
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (φ : Space n → ℝ) (v : Space n) :
    (∫ x in translateSet E v, φ x ∂volume) =
      ∫ x in E, φ (x + v) ∂volume := by
  let E' := toMeasurable volume E
  have hE' : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hae : E' =ᵐ[volume] E := hE.toMeasurable_ae_eq
  have htrans : translateSet E' v =ᵐ[volume] translateSet E v := by
    apply measure_symmDiff_eq_zero_iff.mp
    rw [translateSet_symmDiff, volume_translateSet]
    exact measure_symmDiff_eq_zero_iff.mpr hae
  calc
    (∫ x in translateSet E v, φ x ∂volume) =
        ∫ x in translateSet E' v, φ x ∂volume :=
      setIntegral_congr_set htrans.symm
    _ = ∫ x in E', φ (x + v) ∂volume :=
      setIntegral_translate_measurable hE' φ v
    _ = ∫ x in E, φ (x + v) ∂volume := setIntegral_congr_set hae

theorem nullMeasurableSet_translateSet {n : ℕ}
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (v : Space n) : NullMeasurableSet (translateSet E v) volume := by
  let E' := toMeasurable volume E
  have hE' : MeasurableSet E' := measurableSet_toMeasurable _ _
  have htrans : translateSet E' v =ᵐ[volume] translateSet E v := by
    apply measure_symmDiff_eq_zero_iff.mp
    rw [translateSet_symmDiff, volume_translateSet]
    exact measure_symmDiff_eq_zero_iff.mpr hE.toMeasurable_ae_eq
  exact (hE'.preimage (measurable_id.sub_const v)).nullMeasurableSet.congr htrans

private theorem integral_indicator_one_mul {n : ℕ}
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (φ : Space n → ℝ) :
    (∫ x, E.indicator (fun _ => (1 : ℝ)) x * φ x ∂volume) =
      ∫ x in E, φ x ∂volume := by
  let E' := toMeasurable volume E
  have hEm : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hae : E' =ᵐ[volume] E := hE.toMeasurable_ae_eq
  calc
    (∫ x, E.indicator (fun _ => (1 : ℝ)) x * φ x ∂volume) =
        ∫ x, E.indicator φ x ∂volume := by
      congr 1
      funext x
      by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
    _ = ∫ x, E'.indicator φ x ∂volume :=
      integral_congr_ae (indicator_ae_eq_of_ae_eq_set hae).symm
    _ = ∫ x in E', φ x ∂volume := integral_indicator hEm
    _ = ∫ x in E, φ x ∂volume := setIntegral_congr_set hae

theorem integral_charDiff_mul_test {n : ℕ} {E F : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hF : NullMeasurableSet F volume)
    (φ : PerimeterTest n) :
    (∫ x, charDiff E F x * φ.val x ∂volume) =
      (∫ x in E, φ.val x ∂volume) - (∫ x in F, φ.val x ∂volume) := by
  have hφ : Integrable φ.val volume :=
    φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
  have hEm : MeasurableSet (toMeasurable volume E) := measurableSet_toMeasurable _ _
  have hFm : MeasurableSet (toMeasurable volume F) := measurableSet_toMeasurable _ _
  have hEI : Integrable (fun x => E.indicator (fun _ => (1 : ℝ)) x * φ.val x) volume := by
    have hh := hφ.integrableOn.integrable_indicator hEm
    have hae := indicator_ae_eq_of_ae_eq_set (f := φ.val) hE.toMeasurable_ae_eq
    apply hh.congr
    filter_upwards [hae] with x hx
    rw [hx]
    by_cases he : x ∈ E <;> simp [Set.indicator, he]
  have hFI : Integrable (fun x => F.indicator (fun _ => (1 : ℝ)) x * φ.val x) volume := by
    have hh := hφ.integrableOn.integrable_indicator hFm
    have hae := indicator_ae_eq_of_ae_eq_set (f := φ.val) hF.toMeasurable_ae_eq
    apply hh.congr
    filter_upwards [hae] with x hx
    rw [hx]
    by_cases he : x ∈ F <;> simp [Set.indicator, he]
  calc
    (∫ x, charDiff E F x * φ.val x ∂volume) =
        ∫ x, E.indicator (fun _ => (1 : ℝ)) x * φ.val x -
          F.indicator (fun _ => (1 : ℝ)) x * φ.val x ∂volume := by
      congr 1
      funext x
      dsimp [charDiff]
      ring
    _ = _ := by
      rw [integral_sub hEI hFI, integral_indicator_one_mul hE,
        integral_indicator_one_mul hF]

/-- The characteristic-function pairing is exactly the tested translation
increment, up to sign. The absolute value removes that orientation choice. -/
theorem abs_integral_charDiff_translate_mul_test {n : ℕ}
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (φ : PerimeterTest n) (v : Space n) :
    |∫ x, charDiff E (translateSet E v) x * φ.val x ∂volume| =
      |∫ x in E, (φ.val (x + v) - φ.val x) ∂volume| := by
  have hEt : NullMeasurableSet (translateSet E v) volume :=
    nullMeasurableSet_translateSet hE v
  have hφ : Integrable φ.val volume :=
    φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
  have hshift : Integrable (fun x : Space n => φ.val (x + v)) volume := by
    have hψ : Integrable (shiftedPerimeterTest φ v).val volume :=
      (shiftedPerimeterTest φ v).property.1.continuous.integrable_of_hasCompactSupport
        (shiftedPerimeterTest φ v).property.2.1
    simpa only [shiftedPerimeterTest, add_comm] using hψ
  have hpair := integral_charDiff_mul_test hE hEt φ
  rw [setIntegral_translate hE φ.val v] at hpair
  rw [integral_sub hshift.integrableOn hφ.integrableOn]
  rw [hpair]
  exact abs_sub_comm _ _

end CubeWulffV2
