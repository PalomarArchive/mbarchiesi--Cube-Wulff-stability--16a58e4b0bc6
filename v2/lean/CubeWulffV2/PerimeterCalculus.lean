module

public import CubeWulffV2.Target
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.Algebra.Support

@[expose] public section

/-!
Basic properties of the concrete distributional perimeter.  In particular,
the variation depends only on the Lebesgue a.e. class of the set.
-/

namespace CubeWulffV2

open MeasureTheory
open scoped ENNReal

/-- Finite anisotropic perimeter implies finiteness of every directional
variation occurring in its defining sum. -/
theorem HasFinitePerimeter.directionalVariation_lt_top {n : ℕ}
    {E : Set (Space n)} (hE : HasFinitePerimeter E) (i : Fin n) :
    directionalVariation E i < ∞ := by
  have hsum : (∑ j : Fin n, directionalVariation E j) < ∞ := by
    by_contra h
    have ht : (∑ j : Fin n, directionalVariation E j) = ∞ :=
      top_unique (le_of_not_gt h)
    have hp := hE.2
    rw [perimeterENN, ht, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] at hp
    exact (lt_irrefl _ hp)
  exact (Finset.single_le_sum (fun j hj => bot_le) (Finset.mem_univ i)).trans_lt hsum

/-- Every admissible test integral is controlled by the directional variation. -/
theorem testIntegral_le_directionalVariation {n : ℕ} (E : Set (Space n))
    (i : Fin n) (φ : PerimeterTest n) :
    ENNReal.ofReal |∫ x in E, (fderiv ℝ φ.val x) (Pi.single i 1)| ≤
      directionalVariation E i := by
  unfold directionalVariation
  exact le_iSup (fun ψ : PerimeterTest n =>
    ENNReal.ofReal |∫ x in E, (fderiv ℝ ψ.val x) (Pi.single i 1)|) φ

/-- Directional variation is unchanged by alteration of a set on a null set. -/
theorem directionalVariation_congr_ae {n : ℕ} {E F : Set (Space n)}
    (h : E =ᵐ[volume] F) (i : Fin n) :
    directionalVariation E i = directionalVariation F i := by
  unfold directionalVariation
  congr 1
  funext φ
  rw [setIntegral_congr_set h]

theorem perimeterENN_congr_ae {n : ℕ} {E F : Set (Space n)}
    (h : E =ᵐ[volume] F) : perimeterENN E = perimeterENN F := by
  unfold perimeterENN
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact directionalVariation_congr_ae h i

theorem perimeter_congr_ae {n : ℕ} {E F : Set (Space n)}
    (h : E =ᵐ[volume] F) : perimeter E = perimeter F := by
  unfold perimeter
  rw [perimeterENN_congr_ae h]

theorem deficit_congr_ae {n : ℕ} {E F : Set (Space n)}
    (h : E =ᵐ[volume] F) : deficit E = deficit F := by
  unfold deficit
  rw [perimeter_congr_ae h]

theorem hasFinitePerimeter_congr_ae {n : ℕ} {E F : Set (Space n)}
    (h : E =ᵐ[volume] F) :
    HasFinitePerimeter E ↔ HasFinitePerimeter F := by
  constructor
  · intro hE
    exact ⟨hE.1.congr h, by simpa [perimeterENN_congr_ae h] using hE.2⟩
  · intro hF
    exact ⟨hF.1.congr h.symm, by simpa [perimeterENN_congr_ae h] using hF.2⟩

/-- Translating an admissible test function preserves its admissibility.
This is the test-family closure needed in the BV translation argument. -/
noncomputable def shiftedPerimeterTest {n : ℕ} (φ : PerimeterTest n)
    (v : Space n) : PerimeterTest n :=
  ⟨fun x => φ.val (v + x), by
    have hmap : ContDiff ℝ 1 (fun x : Space n => v + x) :=
      contDiff_const.add contDiff_id
    exact φ.property.1.comp hmap,
    by simpa only [Function.comp_def, Homeomorph.coe_addLeft] using
      φ.property.2.1.comp_homeomorph (Homeomorph.addLeft v),
    by intro x; exact φ.property.2.2 (v + x)⟩

end CubeWulffV2
