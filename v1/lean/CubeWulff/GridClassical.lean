module

public import CubeWulff.GridBoundary
public import CubeWulff.Scalar

@[expose] public section

/-! Classical face-perimeter lower bounds for genuine rectangular grids.
The one-dimensional perimeter is exactly the occupied-run count. -/

namespace CubeWulff.RectangularGrid

open MeasureTheory

theorem facePerimeter_one_eq_runs (G : RectangularGrid 1) (A : Finset G.Index) :
    G.facePerimeter A = (GridFibers.runs (G.fiber A default) : ℝ) := by
  have hsplit : G.facePerimeter A = GridBoundary.verticalFaceSum G A / 2 := by
    classical
    simp [facePerimeter, GridBoundary.verticalFaceSum, GridBoundary.verticalFaceTerm]
  rw [hsplit, GridBoundary.verticalFaceSum_eq_twice_verticalPerimeter]
  have hp : GridFibers.verticalPerimeter G.baseMass (G.fiber A) =
      (GridFibers.runs (G.fiber A default) : ℝ) := by
    simp [GridFibers.verticalPerimeter, baseMass]
  rw [hp]
  ring

theorem facePerimeter_one_ge_one (G : RectangularGrid 1) (A : Finset G.Index)
    (hv : 0 < (volume (G.realize A)).toReal) : 1 ≤ G.facePerimeter A := by
  classical
  have hA : A.Nonempty := by
    by_contra hh
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hh
    simp [hempty, realize] at hv
  obtain ⟨a, ha⟩ := hA
  have hjoin : G.join default (a (Fin.last 0)) = a := by
    funext i
    fin_cases i
    rfl
  have hbit : (G.fiber A default).getD (a (Fin.last 0)).val false = true := by
    rw [G.fiber_getD, hjoin]
    simpa using ha
  have hrun := (GridFibers.runs_pos_iff _).mpr (GridFibers.getD_true_mem hbit)
  rw [facePerimeter_one_eq_runs]
  exact_mod_cast hrun

end CubeWulff.RectangularGrid
