module

public import CubeWulffV2.Asymmetry
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- The quantitative Brunn–Minkowski inequality of Theorem 2 for the open unit
cube and the given Lebesgue representative. The extended nonnegative volume
also covers sums of infinite volume. -/
def TheoremTwo : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (E : Set (Space n)), NullMeasurableSet E volume → volume E = 1 →
    ∀ (t : ℝ), 0 < t → t < 1 →
      ENNReal.ofReal (1 + t * (1 - t) * alpha n E ^ 2 / (64 * (n : ℝ) ^ 2))
        ≤ volume ((1 - t) • E + t • cube n) ^ ((1 : ℝ) / n)

end CubeWulffV2
