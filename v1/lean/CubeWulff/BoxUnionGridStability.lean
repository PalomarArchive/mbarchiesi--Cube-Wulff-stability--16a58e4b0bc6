module

public import CubeWulff.AsymmetryAE
public import CubeWulff.BoxUnionGrid
public import CubeWulff.GridPerimeterEquality
public import CubeWulff.GridStability

@[expose] public section

/-! Classical and quantitative cube Wulff inequalities for finite unions of open boxes. -/

namespace CubeWulff

open MeasureTheory Set

/-- The Wulff inequality for finite unions of boxes of positive volume. -/
theorem IsFiniteBoxUnion.wulff {n : ℕ} {E : Set (Space n)} (hE : IsFiniteBoxUnion E)
    (hn : 1 ≤ n) (hv : 0 < (volume E).toReal) :
    (n : ℝ) * (volume E).toReal ^ (1 - (n : ℝ)⁻¹) ≤ perimeter E := by
  obtain ⟨G, A, hA⟩ := hE.exists_grid_realization
  rw [← measure_congr hA, ← perimeter_congr_ae hA, G.perimeter_realize_eq_facePerimeter]
  exact RectangularGrid.face_wulff n hn G A (by rwa [measure_congr hA])

/-- The quantitative inequality used for the one-dimensional bases of section prisms. -/
theorem IsFiniteBoxUnion.unit_stability_one {E : Set (Space 1)} (hE : IsFiniteBoxUnion E)
    (hv : volume E = 1) : alpha 1 E ^ 2 ≤ 4 * (perimeter E - 1) := by
  obtain ⟨G, A, hA⟩ := hE.exists_grid_realization
  rw [← alpha_eq_of_ae_eq hA, ← perimeter_congr_ae hA, G.perimeter_realize_eq_facePerimeter]
  exact G.alpha_sq_le_four_face_deficit_one A (by rwa [measure_congr hA])

/-- Proposition 1 for actual finite unions of boxes with unit volume. -/
theorem IsFiniteBoxUnion.unit_stability {n : ℕ} {E : Set (Space n)} (hE : IsFiniteBoxUnion E)
    (hn : 2 ≤ n) (hv : volume E = 1) : alpha n E ^ 2 ≤ 72 * (n : ℝ) * deficit E := by
  obtain ⟨G, A, hA⟩ := hE.exists_grid_realization
  rw [deficit, ← alpha_eq_of_ae_eq hA, ← perimeter_congr_ae hA,
    G.perimeter_realize_eq_facePerimeter]
  exact unit_grid_stability n hn G A (by rwa [measure_congr hA])

end CubeWulff
