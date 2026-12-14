module

public import CubeWulffV2.StabilityCoefficientTransfer

@[expose] public section

/-! The all-radius concentration bound and the quantitative Brunn–Minkowski
inequality, assuming the cube case of Barchiesi–Julin's Lemma 3. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal

/-- Equation (42) on every interval of finite terminal volume. -/
theorem parallelRadiusExcess_lowerBound_of_coarea {n : ℕ} (hn : 2 ≤ n)
    (hco : CubeParallelCoareaLaw n) {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hvol : volume E = 1) {r : ℝ} (hr : 0 < r) (hfin : volume (parallelSet n E r) ≠ ⊤) :
    alpha n E ^ 2 / (64 * (n : ℝ) ^ 2) * (r / (1 + r)) ≤ parallelRadiusExcess n E r := by
  convert parallelRadiusExcess_lowerBound_of_coarea_coefficient hn hco
    (scaledStabilityCoefficient_default hn) hE hvol hr hfin using 1
  ring

/-- Theorem 2, equation (10), under the parallel-set coarea law in each relevant dimension. -/
theorem theoremTwo_of_coarea (hco : ∀ n : ℕ, 2 ≤ n → CubeParallelCoareaLaw n) : TheoremTwo :=
  theoremTwo_of_parallelRadiusExcess fun n hn _ hE hvol _ hr hfin =>
    parallelRadiusExcess_lowerBound_of_coarea hn (hco n hn) hE hvol hr hfin

/-- The parallel-volume corollary (11), for every positive radius. -/
theorem theoremTwoVolumeCorollary_of_coarea (hco : ∀ n : ℕ, 2 ≤ n → CubeParallelCoareaLaw n) :
    TheoremTwoVolumeCorollary :=
  theoremTwoVolumeCorollary_of_theoremTwo (theoremTwo_of_coarea hco)

end CubeWulffV2
