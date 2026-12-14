module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# Quantitative Stability of the Cube Wulff Inequality with Optimal Dimensional Dependence (second version)

This Challenge module states Theorem 1 and Proposition 1 of M. Barchiesi,
*Quantitative Stability of the Cube Wulff Inequality with Optimal Dimensional
Dependence* (second version, 2026), using only definitions from Mathlib.
The cube is `(-1/2, 1/2)^n`, the perimeter is half the sum of the distributional
directional variations, and `alpha` is the Fraenkel asymmetry with respect to
translates of the cube.

* `mainLowerBound`: `P_n(E) - n ≥ α_n(E)² / (4 n)`.
* `mainLowerBoundSharp`: `α_n(E)² ≤ (2(n+1) + 4b(n-1)) (P_n(E) - n)` for every
  constant `b` with `(1 - e^{-t})² ≤ b t` for all `t > 0`.
* `smallAsymmetry`: `α_n(E) ≤ √(2n D) + 2n D` with `D = P_n(E) - n`, and its
  equivalent form.
* `mainSharpness`: any constant in the lower bound is at most `n / (8 ⌊n²/4⌋)`.
-/

open MeasureTheory Set
open scoped symmDiff ENNReal

namespace CubeWulffV2Challenge

abbrev Space (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) : Set (Space n) :=
  {x | ∀ i, -(1 / 2 : ℝ) < x i ∧ x i < 1 / 2}

def translatedCube (n : ℕ) (z : Space n) : Set (Space n) :=
  {x | x - z ∈ cube n}

noncomputable def alpha (n : ℕ) (E : Set (Space n)) : ℝ :=
  sInf (Set.range fun z : Space n => (volume (E ∆ translatedCube n z)).toReal)

def PerimeterTest (n : ℕ) :=
  {φ : Space n → ℝ //
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, |φ x| ≤ 1}

noncomputable def directionalVariation {n : ℕ} (E : Set (Space n)) (i : Fin n) : ℝ≥0∞ :=
  ⨆ φ : PerimeterTest n,
    ENNReal.ofReal |∫ x in E, (fderiv ℝ φ.val x) (Pi.single i 1)|

noncomputable def perimeterENN {n : ℕ} (E : Set (Space n)) : ℝ≥0∞ :=
  (∑ i : Fin n, directionalVariation E i) / 2

def HasFinitePerimeter {n : ℕ} (E : Set (Space n)) : Prop :=
  NullMeasurableSet E volume ∧ perimeterENN E < ∞

noncomputable def perimeter {n : ℕ} (E : Set (Space n)) : ℝ :=
  (perimeterENN E).toReal

noncomputable def deficit {n : ℕ} (E : Set (Space n)) : ℝ :=
  perimeter E - n

def EntropyConstantBound (b : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → (1 - Real.exp (-t)) ^ 2 ≤ b * t

def MainLowerBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
    HasFinitePerimeter E → volume E = 1 →
    (1 / (4 * (n : ℝ))) * alpha n E ^ 2 ≤ deficit E

def MainLowerBoundSharp : Prop :=
  ∀ b : ℝ, EntropyConstantBound b →
    ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
      HasFinitePerimeter E → volume E = 1 →
      alpha n E ^ 2 ≤ (2 * ((n : ℝ) + 1) + 4 * b * ((n : ℝ) - 1)) * deficit E

def SmallAsymmetry : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
    HasFinitePerimeter E → volume E = 1 →
    alpha n E ≤ Real.sqrt (2 * (n : ℝ) * deficit E) + 2 * (n : ℝ) * deficit E ∧
      (1 / (2 * (n : ℝ))) *
        (2 * alpha n E / (1 + Real.sqrt (1 + 4 * alpha n E))) ^ 2 ≤ deficit E

def MainSharpness : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ c : ℝ,
    (∀ E : Set (Space n), HasFinitePerimeter E → volume E = 1 →
      c * alpha n E ^ 2 ≤ deficit E) →
    c ≤ (n : ℝ) / (8 * ((n ^ 2 / 4 : ℕ) : ℝ)) ∧
      (Even n → c ≤ 1 / (2 * (n : ℝ))) ∧
      (Odd n → c ≤ (n : ℝ) / (2 * ((n : ℝ) ^ 2 - 1)))

def TheoremOne : Prop := MainLowerBound ∧ MainLowerBoundSharp ∧ MainSharpness

theorem mainLowerBound : MainLowerBound := by
  sorry

theorem mainLowerBoundSharp : MainLowerBoundSharp := by
  sorry

theorem smallAsymmetry : SmallAsymmetry := by
  sorry

theorem mainSharpness : MainSharpness := by
  sorry

theorem theoremOne : TheoremOne := by
  sorry

end CubeWulffV2Challenge
