module

public import CubeWulffV2.RectangularGrid
public import CubeWulffV2.BVTranslation
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! The map sending a set to its masses in finitely many disjoint grid cells
contracts the symmetric-difference distance. This is the finite-dimensional
averaging estimate needed before thresholding cell occupancies. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

/-- A genuine finite uniform cubical grid, with a common mesh in every
coordinate and an arbitrary lower corner. -/
@[reducible] def uniform (n m : ℕ) (h : ℝ) (hh : 0 < h) (origin : Space n) :
    RectangularGrid n where
  count := fun _ => m
  cut := fun i j => origin i + h * (j.val : ℝ)
  increasing := by
    intro i a b hab
    change origin i + h * (a.val : ℝ) < origin i + h * (b.val : ℝ)
    apply add_lt_add_right
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hab) hh

theorem uniform_width (m : ℕ) (h : ℝ) (hh : 0 < h)
    (origin : Space n) (a : (uniform n m h hh origin).Index) (i : Fin n) :
    (uniform n m h hh origin).width a i = h := by
  simp only [width, lower, upper, uniform, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  ring

noncomputable def occupiedMass (E : Set (Space n)) (a : G.Index) : ℝ :=
  (volume (E ∩ G.cell a)).toReal

theorem occupiedMass_nonneg (E : Set (Space n)) (a : G.Index) :
    0 ≤ G.occupiedMass E a := ENNReal.toReal_nonneg

theorem occupiedMass_le_cellMass (E : Set (Space n)) (a : G.Index) :
    G.occupiedMass E a ≤ G.cellMass a := by
  rw [occupiedMass, ← G.volume_cell_real]
  exact measureReal_mono inter_subset_right (G.volume_cell a ▸ ENNReal.ofReal_ne_top)

theorem cellMass_pos (a : G.Index) : 0 < G.cellMass a := by
  unfold cellMass
  exact Finset.prod_pos (fun i _ => G.width_pos a i)

noncomputable def occupiedFraction (E : Set (Space n)) (a : G.Index) : ℝ :=
  G.occupiedMass E a / G.cellMass a

theorem occupiedFraction_nonneg (E : Set (Space n)) (a : G.Index) :
    0 ≤ G.occupiedFraction E a :=
  div_nonneg (G.occupiedMass_nonneg E a) (G.cellMass_pos a).le

theorem occupiedFraction_le_one (E : Set (Space n)) (a : G.Index) :
    G.occupiedFraction E a ≤ 1 := by
  unfold occupiedFraction
  exact (div_le_iff₀ (G.cellMass_pos a)).mpr (by
    simpa only [one_mul] using G.occupiedMass_le_cellMass E a)

/-- Variation of grid-cell masses is at most the global symmetric-difference
mass. There is no boundary regularity assumption on either set. -/
theorem sum_abs_occupiedMass_sub_le_symmDiff
    {E F : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hF : NullMeasurableSet F volume)
    (hEfin : volume E < ⊤) (hFfin : volume F < ⊤)
    (A : Finset G.Index) :
    (∑ a ∈ A, |G.occupiedMass E a - G.occupiedMass F a|) ≤
      (volume (E ∆ F)).toReal := by
  let D : Set (Space n) := E ∆ F
  have hDfin : volume D ≠ ⊤ := measure_symmDiff_ne_top hEfin.ne hFfin.ne
  have hpair : PairwiseDisjoint (↑A) (fun a => D ∩ G.cell a) := by
    intro a ha b hb hab
    exact (G.cells_disjoint hab).mono inter_subset_right inter_subset_right
  have hnull : ∀ a ∈ A, NullMeasurableSet (D ∩ G.cell a) volume := by
    intro a _
    exact (hE.symmDiff hF).inter (G.measurableSet_cell a).nullMeasurableSet
  have hfin : ∀ a ∈ A, volume (D ∩ G.cell a) ≠ ⊤ := by
    intro a _
    exact (measure_lt_top_of_subset inter_subset_left hDfin).ne
  have hsum : (∑ a ∈ A, (volume (D ∩ G.cell a)).toReal) ≤
      (volume D).toReal := by
    change (∑ a ∈ A, volume.real (D ∩ G.cell a)) ≤ volume.real D
    rw [← measureReal_biUnion_finset₀ hpair.aedisjoint hnull hfin]
    apply measureReal_mono
    · intro x hx
      obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
      exact hxa.1
    · exact hDfin
  calc
    (∑ a ∈ A, |G.occupiedMass E a - G.occupiedMass F a|) ≤
        ∑ a ∈ A, (volume (D ∩ G.cell a)).toReal := by
          apply Finset.sum_le_sum
          intro a ha
          have hefin : volume (E ∩ G.cell a) ≠ ⊤ :=
            (measure_lt_top_of_subset inter_subset_left hEfin.ne).ne
          have hffin : volume (F ∩ G.cell a) ≠ ⊤ :=
            (measure_lt_top_of_subset inter_subset_left hFfin.ne).ne
          have h := abs_measureReal_sub_le_measureReal_symmDiff'
            (hE.inter (G.measurableSet_cell a).nullMeasurableSet)
            (hF.inter (G.measurableSet_cell a).nullMeasurableSet) hefin hffin
          simpa only [occupiedMass, Measure.real, D, inter_symmDiff_distrib_right] using h
    _ ≤ (volume D).toReal := hsum

/-- Cell averaging is an L¹ contraction, with each cell weighted by its true
Lebesgue mass. The fractions lie in `[0,1]`, so the finite threshold-coarea
identity applies to them without extra clipping. -/
theorem sum_weighted_abs_occupiedFraction_sub_le_symmDiff
    {E F : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hF : NullMeasurableSet F volume)
    (hEfin : volume E < ⊤) (hFfin : volume F < ⊤)
    (A : Finset G.Index) :
    (∑ a ∈ A, G.cellMass a *
      |G.occupiedFraction E a - G.occupiedFraction F a|) ≤
      (volume (E ∆ F)).toReal := by
  have hcell (a : G.Index) : G.cellMass a *
      |G.occupiedFraction E a - G.occupiedFraction F a| =
      |G.occupiedMass E a - G.occupiedMass F a| := by
    have hp := G.cellMass_pos a
    have hmul : G.cellMass a *
        (G.occupiedFraction E a - G.occupiedFraction F a) =
        G.occupiedMass E a - G.occupiedMass F a := by
      unfold occupiedFraction
      field_simp
    calc
      G.cellMass a *
          |G.occupiedFraction E a - G.occupiedFraction F a| =
          |G.cellMass a *
            (G.occupiedFraction E a - G.occupiedFraction F a)| := by
              rw [abs_mul, abs_of_pos hp]
      _ = |G.occupiedMass E a - G.occupiedMass F a| := by rw [hmul]
  simp_rw [hcell]
  exact G.sum_abs_occupiedMass_sub_le_symmDiff hE hF hEfin hFfin A

/-- The finite-grid averaging of a set inherits the exact coordinate BV
translation bound. This is the analytic estimate needed to control adjacent
cell differences once neighboring cells are identified by translation. -/
theorem sum_weighted_abs_occupiedFraction_translate_le
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hEfin : volume E < ⊤) (i : Fin n) (h : ℝ) (hh : 0 ≤ h)
    (hvar : directionalVariation E i < ⊤) (A : Finset G.Index) :
    (∑ a ∈ A, G.cellMass a *
      |G.occupiedFraction E a -
        G.occupiedFraction
          (translateSet E (h • (Pi.single i (1 : ℝ) : Space n))) a|) ≤
      h * (directionalVariation E i).toReal := by
  let v : Space n := h • (Pi.single i (1 : ℝ) : Space n)
  have hT : NullMeasurableSet (translateSet E v) volume :=
    nullMeasurableSet_translateSet hE v
  have hTfin : volume (translateSet E v) < ⊤ := by
    rwa [volume_translateSet]
  exact (G.sum_weighted_abs_occupiedFraction_sub_le_symmDiff hE hT
    hEfin hTfin A).trans (symmDiff_translate_coordinate_le hE hEfin i h hh hvar)

end RectangularGrid

end CubeWulffV2
