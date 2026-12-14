module

public import CubeWulffV2.Asymmetry
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The geometric target, with a concrete perimeter

`directionalVariation` is the distributional dual definition of `|Dᵢ χ_E|(ℝⁿ)`
by C¹ compactly supported scalar test functions bounded by 1. It is *not* an
arbitrary perimeter parameter. De Giorgi's reduced-boundary integral
representation is not formalised in this project. The following definitions
state the intended geometric theorem.
-/

open MeasureTheory
open scoped ENNReal

namespace CubeWulffV2

/-- Scalar test functions in the dual characterization of directional BV. -/
def PerimeterTest (n : ℕ) :=
  {φ : Space n → ℝ //
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, |φ x| ≤ 1}

/-- The distributional variation in coordinate direction `i`, possibly infinite. -/
noncomputable def directionalVariation {n : ℕ} (E : Set (Space n)) (i : Fin n) : ℝ≥0∞ :=
  ⨆ φ : PerimeterTest n,
    ENNReal.ofReal |∫ x in E, (fderiv ℝ φ.val x) (Pi.single i 1)|

/-- Cube anisotropic perimeter, retaining the value `∞`. -/
noncomputable def perimeterENN {n : ℕ} (E : Set (Space n)) : ℝ≥0∞ :=
  (∑ i : Fin n, directionalVariation E i) / 2

/-- Lebesgue measurability is expressed by null measurability, not just Borel
measurability. The target propositions assume this finiteness condition before
using the real perimeter; as a total function, `ENNReal.toReal` sends ∞ to 0. -/
def HasFinitePerimeter {n : ℕ} (E : Set (Space n)) : Prop :=
  NullMeasurableSet E volume ∧ perimeterENN E < ∞

noncomputable def perimeter {n : ℕ} (E : Set (Space n)) : ℝ :=
  (perimeterENN E).toReal

noncomputable def deficit {n : ℕ} (E : Set (Space n)) : ℝ :=
  perimeter E - n

/-- Admissible constants `b` in the scalar inequality `(1 - e^{-t})² ≤ b t`,
`t > 0`. The constant `b` of equation (5) is the least admissible one. -/
def EntropyConstantBound (b : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → (1 - Real.exp (-t)) ^ 2 ≤ b * t

/-- The constant `b = max_{t>0} (1 - e^{-t})² / t` of equation (5). -/
noncomputable def entropyConstant : ℝ :=
  sSup ((fun t : ℝ => (1 - Real.exp (-t)) ^ 2 / t) '' Set.Ioi 0)

/-- First assertion of Theorem 1, equation (4), proved as `mainLowerBound` in
`Main.lean`. -/
def MainLowerBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
    HasFinitePerimeter E → volume E = 1 →
    (1 / (4 * (n : ℝ))) * alpha n E ^ 2 ≤ deficit E

/-- The first inequality of equation (6), for every admissible constant `b`.
Since the constant of equation (5) is the least admissible one, this is
equivalent to the statement with that constant. -/
def MainLowerBoundSharp : Prop :=
  ∀ b : ℝ, EntropyConstantBound b →
    ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
      HasFinitePerimeter E → volume E = 1 →
      alpha n E ^ 2 ≤ (2 * ((n : ℝ) + 1) + 4 * b * ((n : ℝ) - 1)) * deficit E

/-- Proposition 1, in the two equivalent forms (8) and (9). -/
def SmallAsymmetry : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
    HasFinitePerimeter E → volume E = 1 →
    alpha n E ≤ Real.sqrt (2 * (n : ℝ) * deficit E) + 2 * (n : ℝ) * deficit E ∧
      (1 / (2 * (n : ℝ))) *
        (2 * alpha n E / (1 + Real.sqrt (1 + 4 * alpha n E))) ^ 2 ≤ deficit E

/-- Last assertion of Theorem 1, proved in
`GeometricSharpness.mainSharpness`: any constant replacing `1/(4n)` is at most
`n / (8 ⌊n²/4⌋)`, which equals `1/(2n)` for even `n` and `n / (2(n² - 1))` for
odd `n`. -/
def MainSharpness : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ c : ℝ,
    (∀ E : Set (Space n), HasFinitePerimeter E → volume E = 1 →
      c * alpha n E ^ 2 ≤ deficit E) →
    c ≤ (n : ℝ) / (8 * ((n ^ 2 / 4 : ℕ) : ℝ)) ∧
      (Even n → c ≤ 1 / (2 * (n : ℝ))) ∧
      (Odd n → c ≤ (n : ℝ) / (2 * ((n : ℝ) ^ 2 - 1)))

def TheoremOne : Prop := MainLowerBound ∧ MainLowerBoundSharp ∧ MainSharpness

end CubeWulffV2
