module

public import CubeWulff.RectangularGrid
public import CubeWulff.OneSidedRecovery

@[expose] public section

/-! Interfaces for the grid proof. The finite-grid proposition below is proved in
`GridStability.lean`. This module gives the reduction from grid stability and
actual recovery sequences to the general-set lower bound. -/

namespace CubeWulff

open MeasureTheory Filter
open scoped Topology symmDiff

/-- The discrete stability statement, proved in `GridStability.lean`, with the
explicit face quantity and actual realized sets. -/
def FiniteGridStability : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G : RectangularGrid n) (A : Finset G.Index) (r : ℝ),
    0 < r → volume (G.realize A) = ENNReal.ofReal r ^ n →
    cubeMismatch n (G.realize A) r ^ 2 ≤
      72 * (n : ℝ) * r ^ (n + 1) * (G.facePerimeter A - (n : ℝ) * r ^ (n - 1))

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

/-- Discharges the limiting step for the constant 72, with both
inputs exposed as ordinary theorem arguments. -/
theorem mainLowerBound_of_gridStability_and_recovery
    (hgrid : FiniteGridStability)
    (hrecovery : ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
      HasFinitePerimeter E → volume E = 1 → Nonempty (GridRecovery n E)) :
    MainLowerBound := by
  intro n hn E hE hvol
  obtain ⟨R⟩ := hrecovery n hn E hE hvol
  exact lowerBound_of_oneSidedRecovery hn hvol
    (fun k => (R.grid k).realize (R.occupied k)) R.radius
    (fun k => (R.grid k).facePerimeter (R.occupied k)) R.error
    (fun k => (R.grid k).volume_realize_ne_top (R.occupied k))
    (fun k => (R.radius_pos k).le) R.radius_tendsto R.symmetricDifference
    R.error_tendsto R.face_bound
    (fun k => hgrid n hn (R.grid k) (R.occupied k) (R.radius k)
      (R.radius_pos k) (R.volume_eq k))

end CubeWulff
