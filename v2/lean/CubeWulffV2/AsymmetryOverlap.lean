module

public import CubeWulffV2.BoxGeometry

@[expose] public section

/-! Equation (14): the overlap with a translated cube bounds the asymmetry. -/

namespace CubeWulffV2

open MeasureTheory
open scoped symmDiff

/-- Equation (14): `|E ∩ (z + Q_n)| ≤ 1 - α_n(E) / 2` for sets of unit volume. -/
theorem alpha_le_two_mul_one_sub_inter {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hvol : volume E = 1) (z : Space n) :
    alpha n E ≤ 2 * (1 - (volume (E ∩ translatedCube n z)).toReal) := by
  have hQ := (measurableSet_translatedCube n z).nullMeasurableSet (μ := volume)
  have h := symmDiff_real_formula hE hQ (by rw [hvol]; norm_num)
    (by rw [volume_translatedCube]; norm_num)
  rw [hvol, volume_translatedCube, ENNReal.toReal_one] at h
  have hc := alpha_le_candidate n E z
  rw [h] at hc
  linarith

end CubeWulffV2
