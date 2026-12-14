module

public import CubeWulffV2.GridFaceCoarea
public import CubeWulffV2.GridThresholdError

@[expose] public section

/-! A single actual threshold simultaneously controls perimeter, error, and
positive volume. This is the selection step in grid recovery. -/

namespace CubeWulffV2.RectangularGrid
open MeasureTheory Set
open scoped symmDiff

variable {n : ℕ} (G : RectangularGrid n)

theorem integrable_facePerimeter_threshold (E : Set (Space n)) :
    IntegrableOn (fun t => G.facePerimeter (G.thresholdOccupancy E t)) (Set.Ioo (0 : ℝ) 1) := by
  simp_rw [G.facePerimeter_threshold_eq_faceBitCost]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro a _
  exact integrable_finsetSum _ (fun i _ => G.integrableOn_thresholdFaceBitCost E a i)

/-- An averaged perimeter and distance bound selects an occupancy for any
finite-volume set, including a null set. -/
theorem exists_threshold_approximation_finite {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hP : (∫ t in Set.Ioo (0 : ℝ) 1,
      G.facePerimeter (G.thresholdOccupancy E t)) ≤ perimeter E + ε / 2)
    (herr : (∫ t in Set.Ioo (0 : ℝ) 1,
      (volume (E ∆ G.realize (G.thresholdOccupancy E t))).toReal) ≤
        ε ^ 2 / (2 * (perimeter E + 1))) :
    ∃ A : Finset G.Index, (volume (G.realize A ∆ E)).toReal ≤ ε ∧
      G.facePerimeter A ≤ perimeter E + ε := by
  have hP0 : 0 ≤ perimeter E := ENNReal.toReal_nonneg
  have hP1 : 0 < perimeter E + 1 := by linarith
  let L := (perimeter E + 1) / ε
  have hL : 0 < L := div_pos hP1 hε
  have hcost : (perimeter E + ε / 2) + L * (ε ^ 2 / (2 * (perimeter E + 1))) =
      perimeter E + ε := by
    dsimp [L]
    field_simp
    ring
  obtain ⟨t, ht, hper, hdist⟩ := exists_threshold_recovery_bounds
    (fun t => G.facePerimeter (G.thresholdOccupancy E t))
    (fun t => (volume (E ∆ G.realize (G.thresholdOccupancy E t))).toReal)
    hL (G.integrable_facePerimeter_threshold E) (G.integrable_threshold_error hE hEfin)
    (fun t _ => G.facePerimeter_nonneg _) (fun _ _ => ENNReal.toReal_nonneg) hP herr
  rw [hcost] at hper hdist
  have hquot : (perimeter E + ε) / L ≤ ε := by
    apply (div_le_iff₀ hL).mpr
    have hid : ε * L = perimeter E + 1 := by
      dsimp [L]
      field_simp
    rw [hid]
    linarith
  have hd : (volume (G.realize (G.thresholdOccupancy E t) ∆ E)).toReal ≤ ε := by
    rw [symmDiff_comm]
    exact hdist.trans hquot
  exact ⟨G.thresholdOccupancy E t, hd, hper⟩

/-- Quantitative threshold selection on a concrete grid. The hypotheses are
averaged estimates; the output is an actual positive-volume occupied grid. -/
theorem exists_threshold_approximation {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hvol : volume E = 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hP : (∫ t in Set.Ioo (0 : ℝ) 1,
      G.facePerimeter (G.thresholdOccupancy E t)) ≤ perimeter E + ε / 2)
    (herr : (∫ t in Set.Ioo (0 : ℝ) 1,
      (volume (E ∆ G.realize (G.thresholdOccupancy E t))).toReal) ≤
        ε ^ 2 / (2 * (perimeter E + 1))) :
    ∃ A : Finset G.Index, 0 < (volume (G.realize A)).toReal ∧
      (volume (G.realize A ∆ E)).toReal ≤ ε ∧
      G.facePerimeter A ≤ perimeter E + ε := by
  have hEfin : volume E ≠ ⊤ := by rw [hvol]; norm_num
  obtain ⟨A, hd, hper⟩ := G.exists_threshold_approximation_finite hE hEfin hε hε1 hP herr
  refine ⟨A, ?_, hd, hper⟩
  have hm := abs_measureReal_sub_le_measureReal_symmDiff'
    (G.measurableSet_realize A).nullMeasurableSet hE
    (G.volume_realize_ne_top _) hEfin
  simp only [Measure.real, hvol, ENNReal.toReal_one] at hm
  have hh := (abs_le.mp (hm.trans hd)).1
  linarith

end CubeWulffV2.RectangularGrid
