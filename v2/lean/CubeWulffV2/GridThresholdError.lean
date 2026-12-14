module

public import CubeWulffV2.GridThreshold

@[expose] public section

/-! Exact threshold approximation errors for actual grid-cell averages. -/

namespace CubeWulffV2
open MeasureTheory Set
open scoped symmDiff

namespace RectangularGrid
variable {n : ℕ} (G : RectangularGrid n)

theorem sum_occupiedMass (E : Set (Space n)) (hE : NullMeasurableSet E volume)
    (hEfin : volume E ≠ ⊤) (A : Finset G.Index) :
    (∑ a ∈ A, G.occupiedMass E a) = (volume (E ∩ G.realize A)).toReal := by
  have heq : E ∩ G.realize A = ⋃ a ∈ A, E ∩ G.cell a := by
    ext x
    simp [realize]
  rw [heq]
  symm
  apply measureReal_biUnion_finset₀
  · intro a _ b _ hab
    exact ((G.cells_disjoint hab).mono inter_subset_right inter_subset_right).aedisjoint
  · intro a _
    exact hE.inter (G.measurableSet_cell a).nullMeasurableSet
  · intro a _
    exact measure_ne_top_of_subset inter_subset_left hEfin

theorem symmetricDifference_realize_formula {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤)
    (A : Finset G.Index) :
    (volume (E ∆ G.realize A)).toReal = (volume E).toReal +
      ∑ a ∈ A, (G.cellMass a - 2 * G.occupiedMass E a) := by
  rw [symmDiff_real_formula hE (G.measurableSet_realize A).nullMeasurableSet hEfin
    (G.volume_realize_ne_top A), G.volume_realize_real, ← G.sum_occupiedMass E hE hEfin A]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem threshold_error_formula {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤) (t : ℝ) :
    (volume (E ∆ G.realize (G.thresholdOccupancy E t))).toReal =
      (volume E).toReal + ∑ a : G.Index,
        (G.cellMass a - 2 * G.occupiedMass E a) * levelBit (G.occupiedFraction E a) t := by
  classical
  rw [G.symmetricDifference_realize_formula hE hEfin, thresholdOccupancy, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : t < G.occupiedFraction E a <;> simp [levelBit, ha]

theorem integrable_threshold_error {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤) :
    IntegrableOn (fun t => (volume (E ∆ G.realize (G.thresholdOccupancy E t))).toReal)
      (Set.Ioo (0 : ℝ) 1) := by
  simp_rw [G.threshold_error_formula hE hEfin]
  apply Integrable.add
  · exact integrableOn_const (by simp [Real.volume_Ioo])
  · apply integrable_finsetSum
    intro a _
    exact (integrableOn_levelBit (G.occupiedFraction E a)).const_mul _

/-- Exact expected approximation error, including the mass outside the finite grid. -/
theorem integral_threshold_error {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
      (volume (E ∆ G.realize (G.thresholdOccupancy E t))).toReal) =
      (volume E).toReal + ∑ a : G.Index,
        (G.cellMass a - 2 * G.occupiedMass E a) * G.occupiedFraction E a := by
  simp_rw [G.threshold_error_formula hE hEfin]
  rw [integral_add]
  · rw [integral_finsetSum]
    · have hc : (∫ _t in Set.Ioo (0 : ℝ) 1, (volume E).toReal) = (volume E).toReal := by
        simp [Real.volume_Ioo, Measure.real]
      rw [hc]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [integral_const_mul, integral_levelBit (G.occupiedFraction_nonneg E a)
        (G.occupiedFraction_le_one E a)]
    · intro a _
      exact (integrableOn_levelBit (G.occupiedFraction E a)).const_mul _
  · exact integrableOn_const (by simp [Real.volume_Ioo])
  · apply integrable_finsetSum
    intro a _
    exact (integrableOn_levelBit (G.occupiedFraction E a)).const_mul _

/-- Thresholding the cell averages is at most twice as far from the original
set, on average, as any occupied set on the same grid. -/
theorem integral_threshold_error_le_twice_gridDistance {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤)
    (B : Finset G.Index) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
      (volume (E ∆ G.realize (G.thresholdOccupancy E t))).toReal) ≤
      2 * (volume (E ∆ G.realize B)).toReal := by
  classical
  rw [G.integral_threshold_error hE hEfin, G.symmetricDifference_realize_formula hE hEfin]
  have hm : (∑ a : G.Index, G.occupiedMass E a) ≤ (volume E).toReal := by
    rw [G.sum_occupiedMass E hE hEfin]
    exact measureReal_mono inter_subset_left hEfin
  have hterm (a : G.Index) :
      (G.cellMass a - 2 * G.occupiedMass E a) * G.occupiedFraction E a ≤
      G.occupiedMass E a +
        2 * (if a ∈ B then G.cellMass a - 2 * G.occupiedMass E a else 0) := by
    have hv := (G.cellMass_pos a).le
    have heq : G.cellMass a * G.occupiedFraction E a = G.occupiedMass E a := by
      unfold occupiedFraction
      field_simp [(G.cellMass_pos a).ne']
    rw [← heq]
    by_cases ha : a ∈ B
    · rw [ite_eq_left ha]
      have hs := mul_nonneg hv (sq_nonneg (G.occupiedFraction E a - 1))
      nlinarith only [hs]
    · rw [ite_eq_right ha]
      have hs := mul_nonneg hv (sq_nonneg (G.occupiedFraction E a))
      nlinarith only [hs]
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset G.Index)) => hterm a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hB : (∑ a : G.Index,
      if a ∈ B then G.cellMass a - 2 * G.occupiedMass E a else 0) =
      ∑ a ∈ B, (G.cellMass a - 2 * G.occupiedMass E a) := by simp
  rw [hB] at hsum
  linarith

end RectangularGrid
end CubeWulffV2
