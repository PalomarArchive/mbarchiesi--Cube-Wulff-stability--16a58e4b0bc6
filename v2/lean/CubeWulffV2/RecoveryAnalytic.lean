module

public import CubeWulffV2.PerimeterCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
Analytic continuity estimates for the test-function definition of perimeter.
These apply to actual measurable subsets of Euclidean space.
-/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff
open scoped ENNReal

/-- A coordinate derivative of an admissible perimeter test is continuous,
compactly supported, integrable, and uniformly bounded. -/
theorem perimeterTest_deriv_bound {n : ℕ} (i : Fin n) (φ : PerimeterTest n) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : Space n, |(fderiv ℝ φ.val x) (Pi.single i 1)| ≤ C) ∧
      Integrable (fun x : Space n => (fderiv ℝ φ.val x) (Pi.single i 1)) volume := by
  let f : Space n → ℝ := fun x => (fderiv ℝ φ.val x) (Pi.single i 1)
  have hcont : Continuous f := by
    have h := φ.property.1.continuous_fderiv_apply (by simp)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hcompact : HasCompactSupport f :=
    φ.property.2.1.fderiv_apply ℝ (Pi.single i 1)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcompact
  refine ⟨C, ?_, ?_, hcont.integrable_of_hasCompactSupport hcompact⟩
  · exact (norm_nonneg (f 0)).trans (hC 0)
  · intro x
    simpa only [Real.norm_eq_abs] using hC x

/-- The fundamental theorem of calculus along a coordinate line, with the
same coordinate derivative used in `directionalVariation`. -/
theorem perimeterTest_coordinate_FTC {n : ℕ} (i : Fin n) (φ : PerimeterTest n)
    (x : Space n) (h : ℝ) :
    (∫ t in (0 : ℝ)..h,
      (fderiv ℝ φ.val (x + t • (Pi.single i (1 : ℝ) : Space n)))
        (Pi.single i (1 : ℝ) : Space n)) =
      φ.val (x + h • (Pi.single i (1 : ℝ) : Space n)) - φ.val x := by
  let e : Space n := Pi.single i (1 : ℝ)
  let line : ℝ → Space n := fun t => x + t • e
  have hline : ∀ t, HasDerivAt line e t := by
    intro t
    simpa only [line, id_eq, one_smul] using
      ((hasDerivAt_id t).smul_const e).const_add x
  have hd : ∀ t, HasDerivAt (fun t => φ.val (line t))
      ((fderiv ℝ φ.val (line t)) e) t := by
    intro t
    have hφ := (φ.property.1.differentiable (by simp) (line t)).hasFDerivAt
    simpa only [Function.comp_def] using hφ.comp_hasDerivAt t (hline t)
  have hlineCont : Continuous line :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hderivCont : Continuous (fun t : ℝ => (fderiv ℝ φ.val (line t)) e) := by
    have h := φ.property.1.continuous_fderiv_apply (by simp)
    exact h.comp (hlineCont.prodMk continuous_const)
  have hderivEq : deriv (fun t => φ.val (line t)) =
      fun t => (fderiv ℝ φ.val (line t)) e := by
    funext t
    exact (hd t).deriv
  simpa only [line, e, zero_smul, add_zero] using
    (intervalIntegral.integral_deriv_eq_sub' (a := (0 : ℝ)) (b := h)
      (fun t => φ.val (line t)) hderivEq
      (fun t _ => (hd t).differentiableAt) hderivCont.continuousOn)

/-- Translation of a perimeter test translates its derivative without any
change in the coordinate direction. -/
theorem shiftedPerimeterTest_fderiv_apply {n : ℕ} (φ : PerimeterTest n)
    (v x e : Space n) :
    (fderiv ℝ (shiftedPerimeterTest φ v).val x) e =
      (fderiv ℝ φ.val (v + x)) e := by
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L e)
    (fderiv_comp_add_left (f := φ.val) v)

/-- The variation controls the derivative integral at every translation of
the test. This is the uniform inner-integral estimate used in the BV
translation argument. -/
theorem abs_translated_testIntegral_le_variation {n : ℕ}
    (E : Set (Space n)) (i : Fin n) (φ : PerimeterTest n) (v : Space n)
    (hfin : directionalVariation E i < ∞) :
    |∫ x in E, (fderiv ℝ φ.val (v + x)) (Pi.single i 1)| ≤
      (directionalVariation E i).toReal := by
  have h := testIntegral_le_directionalVariation E i (shiftedPerimeterTest φ v)
  simp_rw [shiftedPerimeterTest_fderiv_apply] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp h

/-- Fubini for an interval integral and a finite-measure set, when the
joint integrand is continuous and uniformly bounded. -/
theorem setIntegral_intervalIntegral_swap {n : ℕ} {E : Set (Space n)}
    {g : Space n → ℝ → ℝ} {C h : ℝ}
    (hEfin : volume E < ∞) (hh : 0 ≤ h)
    (hg : Continuous fun p : Space n × ℝ => g p.1 p.2)
    (hC : ∀ x t, |g x t| ≤ C) :
    (∫ x in E, ∫ t in (0 : ℝ)..h, g x t) =
      ∫ t in (0 : ℝ)..h, ∫ x in E, g x t := by
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEfin⟩
  let ν : Measure ℝ := volume.restrict (Ioc 0 h)
  have : IsFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hgi : Integrable (fun p : Space n × ℝ => g p.1 p.2)
      ((volume.restrict E).prod ν) := by
    apply Integrable.mono' (integrable_const C) hg.aestronglyMeasurable
    filter_upwards [] with p
    simpa only [Real.norm_eq_abs] using hC p.1 p.2
  simpa only [ν, ← intervalIntegral.integral_of_le hh] using
    (integral_integral_swap hgi)

/-- The exact-coefficient BV translation estimate tested against one smooth
compactly supported function. No regularity of the set is needed beyond
finite measure and finite directional variation. -/
theorem perimeterTest_translation_integral_bound {n : ℕ}
    {E : Set (Space n)} (hEfin : volume E < ∞)
    (i : Fin n) (φ : PerimeterTest n) (h : ℝ) (hh : 0 ≤ h)
    (hvar : directionalVariation E i < ∞) :
    |∫ x in E, (φ.val (x + h • (Pi.single i (1 : ℝ) : Space n)) - φ.val x)| ≤
      h * (directionalVariation E i).toReal := by
  let e : Space n := Pi.single i (1 : ℝ)
  let g : Space n → ℝ → ℝ := fun x t => (fderiv ℝ φ.val (x + t • e)) e
  obtain ⟨C, _, hC, _⟩ := perimeterTest_deriv_bound i φ
  have hg : Continuous fun p : Space n × ℝ => g p.1 p.2 := by
    have hf := φ.property.1.continuous_fderiv_apply (by simp)
    exact hf.comp ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
      continuous_const)
  have hgC : ∀ x t, |g x t| ≤ C := by
    intro x t
    exact hC (x + t • e)
  have hswap := setIntegral_intervalIntegral_swap hEfin hh hg hgC
  have hinner : ∀ t : ℝ, |∫ x in E, g x t| ≤
      (directionalVariation E i).toReal := by
    intro t
    simpa only [g, e, add_comm] using
      abs_translated_testIntegral_le_variation E i φ (t • e) hvar
  have hinterval := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := h)
    (f := fun t => ∫ x in E, g x t)
    (C := (directionalVariation E i).toReal)
    (fun t _ => by simpa only [Real.norm_eq_abs] using hinner t)
  have hFTC : (∫ x in E,
        φ.val (x + h • e) - φ.val x) =
      ∫ x in E, ∫ t in (0 : ℝ)..h, g x t := by
    congr 1
    funext x
    exact (perimeterTest_coordinate_FTC i φ x h).symm
  rw [hFTC, hswap]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh, mul_comm] using hinterval

end CubeWulffV2
