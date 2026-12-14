module

public import CubeWulff.GridPerimeterEquality
public import CubeWulff.SectionGluing

@[expose] public section

namespace CubeWulff.RectangularGrid
open MeasureTheory

/-- The last directional variation counts twice the weighted runs of the vertical fibers. -/
theorem vertical_variation_realize {m : ℕ} (G : RectangularGrid (m + 1)) (A : Finset G.Index) :
    (directionalVariation (G.realize A) (Fin.last m)).toReal / 2 =
      GridFibers.verticalPerimeter G.baseMass (G.fiber A) := by
  rw [G.directionalVariation_realize_eq_exposedArea]
  change GridBoundary.verticalFaceSum G A / 2 = _
  rw [GridBoundary.verticalFaceSum_eq_twice_verticalPerimeter]
  ring

end CubeWulff.RectangularGrid
