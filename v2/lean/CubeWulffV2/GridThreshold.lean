module

public import CubeWulffV2.GridAveraging
public import CubeWulffV2.ThresholdCoarea

@[expose] public section

/-! Thresholded occupancy sets on actual finite rectangular grids. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

noncomputable def thresholdOccupancy (E : Set (Space n)) (t : ℝ) :
    Finset G.Index := by
  classical
  exact Finset.univ.filter (fun a => t < G.occupiedFraction E a)

theorem mem_thresholdOccupancy (E : Set (Space n)) (t : ℝ) (a : G.Index) :
    a ∈ G.thresholdOccupancy E t ↔
      levelBit (G.occupiedFraction E a) t = 1 := by
  simp [thresholdOccupancy, levelBit]

/-- Oriented edge layer cake: a threshold includes the first cell and excludes
the second for a set of thresholds of length `(a-b)₊`. -/
theorem integral_levelBit_exposed {a b : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
      levelBit a t * (1 - levelBit b t)) = max (a - b) 0 := by
  have hpoint (t : ℝ) :
      levelBit a t * (1 - levelBit b t) =
        (levelBit a t - levelBit b t +
          |levelBit a t - levelBit b t|) / 2 := by
    by_cases hat : t < a <;> by_cases hbt : t < b <;>
      simp [levelBit, hat, hbt]
  simp_rw [hpoint]
  have hia := integrableOn_levelBit a
  have hib := integrableOn_levelBit b
  have hid := integrableOn_levelBit_difference a b
  rw [integral_div]
  have hsplit :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (levelBit a t - levelBit b t) + |levelBit a t - levelBit b t|) =
      (∫ t in Set.Ioo (0 : ℝ) 1, levelBit a t - levelBit b t) +
      (∫ t in Set.Ioo (0 : ℝ) 1, |levelBit a t - levelBit b t|) :=
    integral_add (hia.sub hib) hid
  rw [hsplit,
    integral_sub hia hib, integral_levelBit ha ha₁,
    integral_levelBit hb hb₁,
    integral_levelBit_difference ha ha₁ hb hb₁]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), max_eq_right (sub_nonpos.mpr hab)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left (sub_nonneg.mpr hba)]
    ring

end RectangularGrid

end CubeWulffV2
