module

public import CubeWulffV2.RectangularGrid
public import CubeWulffV2.OneSidedRecovery

@[expose] public section

/-! One-sided recovery sequences in explicit rectangular grids, used by the
approximation lemma. -/

namespace CubeWulffV2

open MeasureTheory Filter
open scoped Topology symmDiff

/-- One-sided recovery in explicit rectangular grids. No convergence or equality
of the approximants' distributional perimeters is required. -/
structure GridRecovery (n : ℕ) (E : Set (Space n)) where
  grid : ℕ → RectangularGrid n
  occupied : (k : ℕ) → Finset (grid k).Index
  radius : ℕ → ℝ
  radius_pos : ∀ k, 0 < radius k
  volume_eq : ∀ k, volume ((grid k).realize (occupied k)) = ENNReal.ofReal (radius k) ^ n
  radius_tendsto : Tendsto radius atTop (𝓝 1)
  symmetricDifference : Tendsto
    (fun k => (volume ((grid k).realize (occupied k) ∆ E)).toReal) atTop (𝓝 0)
  error : ℕ → ℝ
  error_tendsto : Tendsto error atTop (𝓝 0)
  face_bound : ∀ k, (grid k).facePerimeter (occupied k) ≤ perimeter E + error k

end CubeWulffV2
