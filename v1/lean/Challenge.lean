module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# Quantitative Stability of the Cube Wulff Inequality with Optimal Dimensional Dependence

This Challenge module states Theorem 1 of M. Barchiesi, *Quantitative Stability
of the Cube Wulff Inequality with Optimal Dimensional Dependence* (2026), using
only definitions from Mathlib.

For $n \ge 2$, let $Q_n := (-1/2, 1/2)^n \subset \mathbb{R}^n$ be the open unit
cube, and for a Lebesgue null-measurable set $E \subset \mathbb{R}^n$ of unit
volume ($|E| = 1$), let
$$
  P_n(E) := \frac{1}{2} \sum_{i=1}^n |D_i \chi_E|(\mathbb{R}^n)
$$
be its anisotropic perimeter with respect to $Q_n$, where the directional
variation $|D_i \chi_E|(\mathbb{R}^n)$ is defined in dual distributional form
as the supremum of $\left|\int_E \partial_i \varphi(x)\,dx\right|$ over test
functions $\varphi \in C^1_c(\mathbb{R}^n)$ with $|\varphi| \le 1$. Let
$$
  \alpha_n(E) := \inf_{z \in \mathbb{R}^n} |E \triangle (z + Q_n)|
$$
be the Fraenkel asymmetry of $E$ with respect to translates of $Q_n$.

Theorem 1 states that:
1. (**Quantitative Stability Lower Bound**, `mainLowerBound`): For every $n \ge 2$
   and every set $E \subset \mathbb{R}^n$ of finite anisotropic perimeter with
   $|E| = 1$,
   $$
     P_n(E) - n \ge \frac{1}{72\,n}\,\alpha_n(E)^2.
   $$
2. (**Dimensional Sharpness**, `mainSharpness`): For every $n \ge 2$, any
   constant $c \in \mathbb{R}$ such that $P_n(E) - n \ge c\,\alpha_n(E)^2$ holds
   for all sets $E \subset \mathbb{R}^n$ of finite perimeter and unit volume
   satisfies
   $$
     c \le \frac{n}{8\lfloor n^2/4\rfloor} =
     \begin{cases}
       \dfrac{1}{2n}, & n \text{ even}, \\[6pt]
       \dfrac{n}{2(n^2 - 1)}, & n \text{ odd}.
     \end{cases}
   $$
-/

open MeasureTheory Set
open scoped symmDiff ENNReal

namespace CubeWulffChallenge

/-- Ambient Euclidean space $\mathbb{R}^n$ represented as `Fin n → ℝ`, equipped
with Mathlib's product Lebesgue measure `volume`. -/
abbrev Space (n : ℕ) := Fin n → ℝ

/-- The open unit cube $Q_n = (-1/2, 1/2)^n \subset \mathbb{R}^n$. -/
def cube (n : ℕ) : Set (Space n) :=
  {x | ∀ i, -(1 / 2 : ℝ) < x i ∧ x i < 1 / 2}

/-- The translated open unit cube $z + Q_n = \{x \in \mathbb{R}^n : x - z \in Q_n\}$. -/
def translatedCube (n : ℕ) (z : Space n) : Set (Space n) :=
  {x | x - z ∈ cube n}

/-- Fraenkel asymmetry $\alpha_n(E) = \inf_{z \in \mathbb{R}^n} |E \triangle (z + Q_n)|$
with respect to translates of the unit cube $Q_n$. -/
noncomputable def alpha (n : ℕ) (E : Set (Space n)) : ℝ :=
  sInf (Set.range fun z : Space n => (volume (E ∆ translatedCube n z)).toReal)

/-- Compactly supported $C^1$ scalar test functions $\varphi : \mathbb{R}^n \to \mathbb{R}$
satisfying $|\varphi(x)| \le 1$ for all $x \in \mathbb{R}^n$. -/
def PerimeterTest (n : ℕ) :=
  {φ : Space n → ℝ //
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, |φ x| ≤ 1}

/-- Distributional total variation $|D_i \chi_E|(\mathbb{R}^n) \in [0, \infty]$
of the characteristic function of $E$ in the $i$-th coordinate direction. -/
noncomputable def directionalVariation {n : ℕ} (E : Set (Space n)) (i : Fin n) : ℝ≥0∞ :=
  ⨆ φ : PerimeterTest n,
    ENNReal.ofReal |∫ x in E, (fderiv ℝ φ.val x) (Pi.single i 1)|

/-- Extended-real anisotropic perimeter $P_n(E) = \frac{1}{2} \sum_{i=1}^n |D_i \chi_E|(\mathbb{R}^n)$
associated with the unit cube $Q_n$. -/
noncomputable def perimeterENN {n : ℕ} (E : Set (Space n)) : ℝ≥0∞ :=
  (∑ i : Fin n, directionalVariation E i) / 2

/-- A set $E \subset \mathbb{R}^n$ has finite anisotropic perimeter if it is
Lebesgue null-measurable and $P_n(E) < \infty$. -/
def HasFinitePerimeter {n : ℕ} (E : Set (Space n)) : Prop :=
  NullMeasurableSet E volume ∧ perimeterENN E < ∞

/-- Real-valued anisotropic perimeter $P_n(E)$ of a set $E \subset \mathbb{R}^n$. -/
noncomputable def perimeter {n : ℕ} (E : Set (Space n)) : ℝ :=
  (perimeterENN E).toReal

/-- Anisotropic perimeter deficit $D_n(E) = P_n(E) - n$ of a unit-volume set $E \subset \mathbb{R}^n$. -/
noncomputable def deficit {n : ℕ} (E : Set (Space n)) : ℝ :=
  perimeter E - n

/-- First part of Theorem 1: quantitative stability lower bound
$P_n(E) - n \ge \frac{1}{72n}\alpha_n(E)^2$ for all unit-volume sets of finite
perimeter in $\mathbb{R}^n$ ($n \ge 2$). -/
def MainLowerBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ E : Set (Space n),
    HasFinitePerimeter E → volume E = 1 →
    (1 / (72 * (n : ℝ))) * alpha n E ^ 2 ≤ deficit E

/-- Second part of Theorem 1: optimal dimensional dependence of the stability
constant, $c \le \frac{n}{8\lfloor n^2/4\rfloor}$, giving $c \le \frac{1}{2n}$
for even $n$ and $c \le \frac{n}{2(n^2 - 1)}$ for odd $n$. -/
def MainSharpness : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ c : ℝ,
    (∀ E : Set (Space n), HasFinitePerimeter E → volume E = 1 →
      c * alpha n E ^ 2 ≤ deficit E) →
    c ≤ (n : ℝ) / (8 * ((n ^ 2 / 4 : ℕ) : ℝ)) ∧
      (Even n → c ≤ 1 / (2 * (n : ℝ))) ∧
      (Odd n → c ≤ (n : ℝ) / (2 * ((n : ℝ) ^ 2 - 1)))

/-- Complete statement of Theorem 1, combining the quantitative stability lower
bound and its dimensional sharpness. -/
def TheoremOne : Prop := MainLowerBound ∧ MainSharpness

/-- Quantitative stability lower bound for the cube Wulff inequality (Theorem 1, lower bound). -/
theorem mainLowerBound : MainLowerBound := by
  sorry

/-- Dimensional sharpness of the cube Wulff stability inequality (Theorem 1, upper bound). -/
theorem mainSharpness : MainSharpness := by
  sorry

/-- Theorem 1: quantitative stability of the cube Wulff inequality with optimal dimensional dependence. -/
theorem theoremOne : TheoremOne := by
  sorry

end CubeWulffChallenge
