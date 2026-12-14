module

public import CubeWulffV2.Asymmetry

@[expose] public section

namespace CubeWulffV2

open MeasureTheory Filter
open scoped symmDiff

/-- Almost-everywhere equality preserves cube asymmetry. -/
theorem alpha_eq_of_ae_eq {n : ℕ} {A B : Set (Space n)} (h : A =ᵐ[volume] B) :
    alpha n A = alpha n B := by
  unfold alpha
  congr 1
  apply congrArg Set.range
  funext z
  apply congrArg ENNReal.toReal
  exact measure_congr (EventuallyEqSet.symmDiff h EventuallyEq.rfl)

end CubeWulffV2
