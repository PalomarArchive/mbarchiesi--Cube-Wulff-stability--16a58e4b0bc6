module

public import CubeWulffV2.Products.Basics
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

/-! Homogeneity of the anisotropic perimeter under dilations. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

set_option linter.unusedSectionVars false

theorem divergence_comp_smul (X : V → V) (r : ℝ) (x : V) :
    divergence (fun y => X (r • y)) x = r * divergence X (r • x) := by
  simp [divergence, fderiv_comp_smul]

theorem IsTestField.comp_smul {K : Set V} {X : V → V} (hX : IsTestField K X) {r : ℝ}
    (hr : r ≠ 0) : IsTestField K (fun y => X (r • y)) :=
  ⟨hX.contDiff.comp (contDiff_const_smul r), hX.hasCompactSupport.comp_smul hr,
    fun y => hX.mem_closure (r • y)⟩

theorem anisoPerimeter_smul_le (K E : Set V) {r : ℝ} (hr : 0 < r) :
    anisoPerimeter K (r • E) ≤
      ENNReal.ofReal (r ^ (Module.finrank ℝ V - 1)) * anisoPerimeter K E := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h0 | hpos
  · have : Subsingleton V := Module.finrank_zero_iff.1 h0
    have hrE : r • E = E := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [Subsingleton.elim (r • x) x] using hx
      · intro hy
        exact ⟨y, hy, Subsingleton.elim (r • y) y⟩
    simp [hrE, h0]
  · refine iSup₂_le fun X hX => ?_
    have hint := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure V))
      (divergence X) E hr
    rw [smul_eq_mul] at hint
    have hpow : r ^ Module.finrank ℝ V ≠ 0 := pow_ne_zero _ hr.ne'
    have hint2 : ∫ x in r • E, divergence X x =
        r ^ (Module.finrank ℝ V - 1) * ∫ x in E, divergence (fun y => X (r • y)) x := by
      have h1 : ∫ x in r • E, divergence X x =
          r ^ Module.finrank ℝ V * ∫ x in E, divergence X (r • x) := by
        rw [hint, ← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
      have h2 : r ^ Module.finrank ℝ V = r ^ (Module.finrank ℝ V - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [h1, h2, mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae ( Filter.Eventually.of_forall fun x => ?_ )
      exact (divergence_comp_smul X r x).symm
    rw [hint2, ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    exact mul_le_mul_right (le_anisoPerimeter (hX.comp_smul hr.ne')) _

theorem anisoPerimeter_smul (K E : Set V) {r : ℝ} (hr : 0 < r) :
    anisoPerimeter K (r • E) =
      ENNReal.ofReal (r ^ (Module.finrank ℝ V - 1)) * anisoPerimeter K E := by
  refine le_antisymm (anisoPerimeter_smul_le K E hr) ?_
  have hle := anisoPerimeter_smul_le K (r • E) (inv_pos.2 hr)
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hle
  calc
    ENNReal.ofReal (r ^ (Module.finrank ℝ V - 1)) * anisoPerimeter K E
      ≤ ENNReal.ofReal (r ^ (Module.finrank ℝ V - 1)) *
          (ENNReal.ofReal (r⁻¹ ^ (Module.finrank ℝ V - 1)) * anisoPerimeter K (r • E)) :=
        mul_le_mul_right hle _
    _ = ENNReal.ofReal (r ^ (Module.finrank ℝ V - 1) * r⁻¹ ^ (Module.finrank ℝ V - 1)) *
          anisoPerimeter K (r • E) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    _ = anisoPerimeter K (r • E) := by
        rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one, one_mul]

end CubeWulffV2
