module

public import CubeWulffV2.SignDuality
public import CubeWulffV2.IndicatorTranslation

@[expose] public section

/-! The full coordinate BV translation estimate for actual sets, obtained
from smooth-test duality. No boundary regularity or boundedness is assumed. -/

namespace CubeWulffV2

open MeasureTheory
open scoped symmDiff
open scoped ENNReal

theorem symmDiff_translate_coordinate_le {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E < ∞)
    (i : Fin n) (h : ℝ) (hh : 0 ≤ h)
    (hvar : directionalVariation E i < ∞) :
    (volume (E ∆ translateSet E (h • (Pi.single i (1 : ℝ) : Space n)))).toReal ≤
      h * (directionalVariation E i).toReal := by
  let v : Space n := h • (Pi.single i (1 : ℝ) : Space n)
  have ht := nullMeasurableSet_translateSet hE v
  have htfin : volume (translateSet E v) < ∞ := by rwa [volume_translateSet]
  have hfi := charDiff_integrable hE ht hEfin htfin
  have hbound := sign_norm_le_of_smooth_test_bound hfi
    (charDiff_abs_le_one E (translateSet E v))
    (charDiff_sq_eq_abs E (translateSet E v))
    (C := h * (directionalVariation E i).toReal)
    (fun φ => by
      rw [abs_integral_charDiff_translate_mul_test hE φ v]
      exact perimeterTest_translation_integral_bound hEfin i φ h hh hvar)
  rwa [integral_charDiff_abs hE ht] at hbound

theorem symmDiff_translate_coordinate_le_of_unit_volume {n : ℕ}
    {E : Set (Space n)} (hE : HasFinitePerimeter E) (hvol : volume E = 1)
    (i : Fin n) (h : ℝ) (hh : 0 ≤ h) :
    (volume (E ∆ translateSet E (h • (Pi.single i (1 : ℝ) : Space n)))).toReal ≤
      h * (directionalVariation E i).toReal := by
  apply symmDiff_translate_coordinate_le hE.1 _ i h hh
    (hE.directionalVariation_lt_top i)
  rw [hvol]
  norm_num

end CubeWulffV2
