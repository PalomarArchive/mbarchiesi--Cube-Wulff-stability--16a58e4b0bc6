module

public import CubeWulff

@[expose] public section

/-!
# Solution: Quantitative Stability of the Cube Wulff Inequality

This module imports the `CubeWulff` proof development, restates the Challenge
definitions verbatim in `CubeWulffChallenge`, and supplies the proofs of
`mainLowerBound`, `mainSharpness`, and `theoremOne` by definitional equality
with `CubeWulff.mainLowerBound`, `CubeWulff.mainSharpness`, and
`CubeWulff.theoremOne`.
-/

open MeasureTheory Set
open scoped symmDiff ENNReal

namespace CubeWulffChallenge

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

def MainLowerBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
    HasFinitePerimeter E → volume E = 1 →
    (1 / (72 * (n : ℝ))) * alpha n E ^ 2 ≤ deficit E

def MainSharpness : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ c : ℝ,
    (∀ E : Set (Space n), HasFinitePerimeter E → volume E = 1 →
      c * alpha n E ^ 2 ≤ deficit E) →
    c ≤ (n : ℝ) / (8 * ((n ^ 2 / 4 : ℕ) : ℝ)) ∧
      (Even n → c ≤ 1 / (2 * (n : ℝ))) ∧
      (Odd n → c ≤ (n : ℝ) / (2 * ((n : ℝ) ^ 2 - 1)))

def TheoremOne : Prop := MainLowerBound ∧ MainSharpness

theorem mainLowerBound : MainLowerBound :=
  CubeWulff.mainLowerBound

theorem mainSharpness : MainSharpness :=
  CubeWulff.mainSharpness

theorem theoremOne : TheoremOne :=
  CubeWulff.theoremOne

end CubeWulffChallenge
