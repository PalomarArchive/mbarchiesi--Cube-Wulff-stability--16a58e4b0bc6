module

public import CubeWulffV2.Main
public import CubeWulffV2.AsymmetryRigidity
import CubeWulffV2.CenteredBoxPerimeter
import CubeWulffV2.IndicatorTranslation

@[expose] public section

/-! The equality case of the unit-volume cube Wulff inequality. -/

namespace CubeWulffV2

open MeasureTheory

private theorem directionalVariation_translateSet {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (z : Space n) (i : Fin n) :
    directionalVariation (translateSet E z) i = directionalVariation E i := by
  have hshift : Function.Surjective (fun φ : PerimeterTest n => shiftedPerimeterTest φ z) := by
    intro φ
    refine ⟨shiftedPerimeterTest φ (-z), Subtype.ext ?_⟩
    funext x
    simp [shiftedPerimeterTest]
  unfold directionalVariation
  simp_rw [setIntegral_translate hE]
  simp_rw [add_comm _ z, ← fderiv_comp_add_left]
  exact hshift.iSup_comp (fun φ : PerimeterTest n =>
    ENNReal.ofReal |∫ x in E, (fderiv ℝ φ.val x) (Pi.single i 1)|)

/-- The anisotropic perimeter of every translated unit cube is its dimension. -/
theorem perimeter_translatedCube (n : ℕ) (z : Space n) :
    perimeter (translatedCube n z) = (n : ℝ) := by
  have hbase : translatedCube n 0 = centeredBox n (fun _ => 1) := by
    rw [translatedCube_eq_pi, centeredBox_eq_pi]
    simp
  have hcenter : perimeter (translatedCube n 0) = (n : ℝ) := by
    rw [hbase, perimeter_centeredBox_eq_sum_products n (fun _ => 1) (fun _ => zero_lt_one)]
    simp
  have hmeas := (measurableSet_translatedCube n 0).nullMeasurableSet (μ := volume)
  rw [← zero_add z, ← translateSet_cube]
  unfold perimeter perimeterENN
  simp_rw [directionalVariation_translateSet hmeas]
  exact hcenter

/-- A unit-volume set of finite perimeter attains equality in the cube Wulff inequality
exactly when it agrees almost everywhere with a translated unit cube. -/
theorem perimeter_eq_dimension_iff_ae_eq_translatedCube {n : ℕ} (hn : 2 ≤ n)
    {E : Set (Space n)} (hE : HasFinitePerimeter E) (hvol : volume E = 1) :
    perimeter E = (n : ℝ) ↔ ∃ z : Space n, E =ᵐ[volume] translatedCube n z := by
  constructor
  · intro hp
    have h := mainLowerBound n hn E hE hvol
    rw [deficit, hp, sub_self] at h
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hc : 0 < 1 / (4 * (n : ℝ)) := by positivity
    have hsq : alpha n E ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (by simpa only [mul_zero] using h) hc
    exact (alpha_eq_zero_iff hvol).mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · rintro ⟨z, hz⟩
    rw [perimeter_congr_ae hz, perimeter_translatedCube]

end CubeWulffV2
