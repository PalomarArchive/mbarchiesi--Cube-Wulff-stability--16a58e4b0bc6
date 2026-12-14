module

public import CubeWulffV2.BoxGeometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

/-! The symmetric-difference distance between translated unit cubes. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

private theorem interval_overlap_width (a b : ℝ) :
    min (a + 1 / 2) (b + 1 / 2) - max (a - 1 / 2) (b - 1 / 2) =
      1 - |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left (add_le_add_left h _), max_eq_right (sub_le_sub_right h _),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right (add_le_add_left h _), max_eq_left (sub_le_sub_right h _),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The overlap volume is the product of the coordinate overlap lengths. -/
private theorem volume_inter_translatedCube {n : ℕ} (z w : Space n) :
    (volume (translatedCube n z ∩ translatedCube n w)).toReal =
      ∏ i, max 0 (1 - |z i - w i|) := by
  rw [translatedCube_eq_pi, translatedCube_eq_pi, ← Set.pi_inter_distrib,
    volume_pi_pi, ENNReal.toReal_prod]
  congr 1
  funext i
  rw [Set.Ioo_inter_Ioo, Real.volume_Ioo,
    interval_overlap_width, ENNReal.toReal_ofReal', max_comm]

/-- The mismatch of two unit cubes follows from their overlap and unit volumes. -/
theorem volume_symmDiff_translatedCube {n : ℕ} (z w : Space n) :
    (volume (translatedCube n z ∆ translatedCube n w)).toReal =
      2 - 2 * ∏ i, max 0 (1 - |z i - w i|) := by
  rw [symmDiff_real_formula (measurableSet_translatedCube n z).nullMeasurableSet
    (measurableSet_translatedCube n w).nullMeasurableSet
    (by simp [volume_translatedCube]) (by simp [volume_translatedCube]),
    volume_translatedCube, volume_translatedCube, volume_inter_translatedCube]
  norm_num

/-- A small mismatch bounds the distance between the cube centers. -/
theorem dist_le_volume_symmDiff_translatedCube {n : ℕ} {z w : Space n}
    (h : (volume (translatedCube n z ∆ translatedCube n w)).toReal < 1) :
    dist z w ≤ (volume (translatedCube n z ∆ translatedCube n w)).toReal := by
  apply (dist_pi_le_iff ENNReal.toReal_nonneg).mpr
  intro i
  let width (j : Fin n) : ℝ := max 0 (1 - |z j - w j|)
  have hwidth_nonneg (j : Fin n) : 0 ≤ width j := le_max_left _ _
  have hwidth_le_one (j : Fin n) : width j ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (abs_nonneg _))
  have hoverlap : ∏ j, width j ≤ width i := by
    rw [← Finset.mul_prod_erase Finset.univ width (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (hwidth_nonneg i)
      (Finset.prod_le_one₀ (fun j _ => hwidth_nonneg j) (fun j _ => hwidth_le_one j))
  rw [volume_symmDiff_translatedCube] at h ⊢
  change 2 - 2 * ∏ j, width j < 1 at h
  change dist (z i) (w i) ≤ 2 - 2 * ∏ j, width j
  have hwidth_pos : 0 < width i := by linarith
  have hcoord_pos : 0 < 1 - |z i - w i| := by
    simpa only [width, lt_max_iff, lt_irrefl, false_or] using hwidth_pos
  rw [Real.dist_eq]
  have hwidth_eq : width i = 1 - |z i - w i| := max_eq_right hcoord_pos.le
  rw [hwidth_eq] at hoverlap
  linarith [abs_nonneg (z i - w i)]

end CubeWulffV2
