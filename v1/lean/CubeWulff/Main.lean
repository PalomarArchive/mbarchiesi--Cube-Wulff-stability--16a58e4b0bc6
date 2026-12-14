module

public import CubeWulff.GridStability
public import CubeWulff.GridRecovery
public import CubeWulff.GeometricSharpness

@[expose] public section

/-! Theorem 1: dimension-sharp quantitative cube Wulff stability. -/

namespace CubeWulff

/-- The lower bound with the paper's coefficient 1/(72 n), for every
null-measurable unit-volume set of finite distributional anisotropic perimeter. -/
theorem mainLowerBound : MainLowerBound :=
  mainLowerBound_of_gridStability_and_recovery finite_grid_stability
    (fun n hn _ hE hvol => gridRecovery (by omega : 0 < n) hE hvol)

/-- Both assertions of Theorem 1. -/
theorem theoremOne : TheoremOne := ⟨mainLowerBound, mainSharpness⟩

end CubeWulff
