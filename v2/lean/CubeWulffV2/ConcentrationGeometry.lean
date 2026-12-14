module

public import CubeWulffV2.ScaledAsymmetry
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

/-! Minkowski expansion by open cubes. -/

namespace CubeWulffV2

open Set
open scoped Pointwise

/-- Minkowski addition by the open cube of side length `r`, for the given
representative of `E`. -/
def cubeExpansion (n : ℕ) (E : Set (Space n)) (r : ℝ) : Set (Space n) :=
  E + scaledCube n r 0

theorem isOpen_cubeExpansion (n : ℕ) (E : Set (Space n)) (r : ℝ) :
    IsOpen (cubeExpansion n E r) :=
  IsOpen.add_left (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo))

end CubeWulffV2
