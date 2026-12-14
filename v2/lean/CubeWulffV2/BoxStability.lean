module

public import CubeWulffV2.BoxUnionGrid
public import CubeWulffV2.GridPerimeterEquality
public import CubeWulffV2.AsymmetryAE
public import CubeWulffV2.AsymmetryOverlap
public import CubeWulffV2.EntropyBudget
public import CubeWulffV2.ExcessBound
public import CubeWulffV2.RunOverlap
public import CubeWulffV2.RunPerimeter
public import CubeWulffV2.RunBoxGeometry
public import CubeWulffV2.EntropyAlgebra

@[expose] public section

/-! Proposition 2: stability for finite unions of boxes of unit volume, by the
entropy argument of Sections 2 and 3. -/

namespace CubeWulffV2

open MeasureTheory

/-- Proposition 2 for the union of the occupied cells of a rectangular grid. -/
theorem RectangularGrid.entropy_stability {n : ℕ} (G : RectangularGrid n)
    (A : Finset G.Index) (hn : 2 ≤ n) (hv : volume (G.realize A) = 1)
    {b : ℝ} (hb : EntropyConstantBound b) :
    alpha n (G.realize A) ^ 2 ≤
        (2 * ((n : ℝ) + 1) + 4 * b * ((n : ℝ) - 1)) * deficit (G.realize A) ∧
      alpha n (G.realize A) ≤ Real.sqrt (2 * (n : ℝ) * deficit (G.realize A)) +
        2 * (n : ℝ) * deficit (G.realize A) := by
  have hA : ∑ c ∈ A, G.cellMass c = 1 := by
    rw [← G.volume_realize_real, hv]
    simp
  have hD : deficit (G.realize A) = G.gridDeficit A := by
    rw [deficit, G.perimeter_realize_eq_facePerimeter, G.facePerimeter_eq_sum_runArea]
    rfl
  obtain ⟨hH, hHS, hSD, hT, hTH⟩ := G.entropy_budget A hA
  have hw := G.excess_sq_le A hA (by omega) (hH.trans (hHS.trans hSD))
  obtain ⟨C, hC, hov⟩ := G.exists_runs_overlap A hA
  obtain ⟨z, hz⟩ := G.exists_translatedCube_inter_ge A C hC
  have hα := alpha_le_two_mul_one_sub_inter (G.measurableSet_realize A).nullMeasurableSet hv z
  rw [hD]
  exact entropy_algebra (by omega) hb (alpha_nonneg _ _) hH hHS hSD hT hTH
    (G.excess_nonneg A) hw (by linarith)

/-- Proposition 2, equations (33) and (34), for every admissible constant `b`. -/
theorem IsFiniteBoxUnion.entropy_stability {n : ℕ} {E : Set (Space n)}
    (hE : IsFiniteBoxUnion E) (hn : 2 ≤ n) (hv : volume E = 1)
    {b : ℝ} (hb : EntropyConstantBound b) :
    alpha n E ^ 2 ≤ (2 * ((n : ℝ) + 1) + 4 * b * ((n : ℝ) - 1)) * deficit E ∧
      alpha n E ≤ Real.sqrt (2 * (n : ℝ) * deficit E) + 2 * (n : ℝ) * deficit E := by
  obtain ⟨G, A, hA⟩ := hE.exists_grid_realization
  have hu := (measure_congr hA).trans hv
  simpa only [alpha_eq_of_ae_eq hA, deficit_congr_ae hA] using G.entropy_stability A hn hu hb

end CubeWulffV2
