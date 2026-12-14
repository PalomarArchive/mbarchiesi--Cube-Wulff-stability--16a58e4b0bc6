module

public import CubeWulffV2.ScaledAsymmetry
public import CubeWulffV2.GridScaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Homogeneity of cube mismatch for actual sets. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

def dilateSet {n : ℕ} (c : ℝ) (E : Set (Space n)) : Set (Space n) :=
  (fun x => fun i => x i / c) ⁻¹' E

theorem volume_dilateSet {n : ℕ} {c : ℝ} (hc : 0 < c) (E : Set (Space n)) :
    volume (dilateSet c E) = ENNReal.ofReal (c ^ n) * volume E := by
  have hm := Measure.addHaar_preimage_smul (volume : Measure (Space n))
    (inv_ne_zero hc.ne') E
  simpa [dilateSet, Space, Pi.smul_def, smul_eq_mul, div_eq_mul_inv,
    mul_comm, inv_pow, abs_of_pos (pow_pos hc n)] using hm

theorem volume_dilateSet_real {n : ℕ} {c : ℝ} (hc : 0 < c) (E : Set (Space n)) :
    (volume (dilateSet c E)).toReal = c ^ n * (volume E).toReal := by
  rw [volume_dilateSet hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hc n).le]

theorem dilateSet_symmDiff {n : ℕ} (c : ℝ) (E F : Set (Space n)) :
    dilateSet c (E ∆ F) = dilateSet c E ∆ dilateSet c F := rfl

theorem dilateSet_scaledCube {n : ℕ} {c : ℝ} (hc : 0 < c) (r : ℝ) (z : Space n) :
    dilateSet c (scaledCube n r z) = scaledCube n (c * r) (fun i => c * z i) := by
  ext x
  simp only [dilateSet, Set.mem_preimage, scaledCube, Set.mem_pi, Set.mem_univ,
    forall_const, Set.mem_Ioo]
  apply forall_congr'
  intro i
  rw [lt_div_iff₀ hc, div_lt_iff₀ hc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem scaled_candidate_dilate {n : ℕ} {c : ℝ} (hc : 0 < c)
    (E : Set (Space n)) (r : ℝ) (z : Space n) :
    (volume (dilateSet c E ∆ scaledCube n (c * r) (fun i => c * z i))).toReal =
      c ^ n * (volume (E ∆ scaledCube n r z)).toReal := by
  rw [← dilateSet_scaledCube hc, ← dilateSet_symmDiff, volume_dilateSet_real hc]

theorem cubeMismatch_dilateSet {n : ℕ} {c : ℝ} (hc : 0 < c)
    (E : Set (Space n)) (r : ℝ) :
    cubeMismatch n (dilateSet c E) (c * r) = c ^ n * cubeMismatch n E r := by
  have hcn : 0 < c ^ n := pow_pos hc n
  apply le_antisymm
  · have hh : cubeMismatch n (dilateSet c E) (c * r) / c ^ n ≤ cubeMismatch n E r := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨z, rfl⟩
      apply (div_le_iff₀ hcn).mpr
      have h := cubeMismatch_le_candidate n (dilateSet c E) (c * r)
        (fun i => c * z i)
      rw [scaled_candidate_dilate hc] at h
      simpa only [mul_comm] using h
    simpa only [mul_comm] using (div_le_iff₀ hcn).mp hh
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    have h := mul_le_mul_of_nonneg_left
      (cubeMismatch_le_candidate n E r (fun i => z i / c)) hcn.le
    rw [← scaled_candidate_dilate hc] at h
    have hz : (fun i => c * (z i / c)) = z := by
      funext i
      exact mul_div_cancel₀ (z i) hc.ne'
    rwa [hz] at h

theorem RectangularGrid.realize_scale_eq_dilateSet {n : ℕ} (G : RectangularGrid n)
    {c : ℝ} (hc : 0 < c) (A : Finset G.Index) :
    (G.scale c hc).realize A = dilateSet c (G.realize A) := by
  ext x
  exact G.mem_realize_scale_iff c hc A x

end CubeWulffV2
