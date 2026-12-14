module

public import CubeWulffV2.RectangularGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Positive homotheties of actual rectangular grids. These preserve the
occupancy data and scale volume and exposed-face perimeter exactly. -/

namespace CubeWulffV2.RectangularGrid

open MeasureTheory

variable {n : ℕ} (G : RectangularGrid n)

@[reducible] def scale (c : ℝ) (hc : 0 < c) : RectangularGrid n where
  count := G.count
  cut i j := c * G.cut i j
  increasing i := fun _ _ h => mul_lt_mul_of_pos_left (G.increasing i h) hc

theorem width_scale (c : ℝ) (hc : 0 < c) (a : G.Index) (i : Fin n) :
    (G.scale c hc).width a i = c * G.width a i := by
  simp only [width, upper, lower, scale]
  ring

theorem cellMass_scale (c : ℝ) (hc : 0 < c) (a : G.Index) :
    (G.scale c hc).cellMass a = c ^ n * G.cellMass a := by
  simp only [cellMass, G.width_scale c hc, Finset.prod_mul_distrib]
  simp

theorem volume_realize_scale_real (c : ℝ) (hc : 0 < c) (A : Finset G.Index) :
    (volume ((G.scale c hc).realize A)).toReal =
      c ^ n * (volume (G.realize A)).toReal := by
  rw [(G.scale c hc).volume_realize_real, G.volume_realize_real, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => G.cellMass_scale c hc a)

theorem next_scale_iff (c : ℝ) (hc : 0 < c) (a b : G.Index) (i : Fin n) :
    (G.scale c hc).Next a b i ↔ G.Next a b i := Iff.rfl

theorem faceArea_scale (c : ℝ) (hc : 0 < c) (a : G.Index) (i : Fin n) :
    (G.scale c hc).faceArea a i = c ^ (n - 1) * G.faceArea a i := by
  classical
  simp only [faceArea, G.width_scale c hc, Finset.prod_mul_distrib]
  simp

theorem facePerimeter_scale (c : ℝ) (hc : 0 < c) (A : Finset G.Index) :
    (G.scale c hc).facePerimeter A = c ^ (n - 1) * G.facePerimeter A := by
  classical
  unfold facePerimeter
  simp_rw [G.faceArea_scale c hc, G.next_scale_iff c hc]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring_nf

theorem mem_cell_scale_iff (c : ℝ) (hc : 0 < c) (a : G.Index) (x : Space n) :
    x ∈ (G.scale c hc).cell a ↔ (fun i => x i / c) ∈ G.cell a := by
  simp only [cell, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo,
    lower, upper, scale]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨(lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using hl),
      (div_lt_iff₀ hc).mpr (by simpa only [mul_comm] using hu)⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by simpa only [mul_comm] using (lt_div_iff₀ hc).mp hl,
      by simpa only [mul_comm] using (div_lt_iff₀ hc).mp hu⟩

theorem mem_realize_scale_iff (c : ℝ) (hc : 0 < c) (A : Finset G.Index)
    (x : Space n) :
    x ∈ (G.scale c hc).realize A ↔ (fun i => x i / c) ∈ G.realize A := by
  simp only [mem_realize, G.mem_cell_scale_iff c hc]

theorem normalization_factor_pow (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    (v ^ (-(n : ℝ)⁻¹)) ^ n = v⁻¹ := by
  rw [← Real.rpow_mul_natCast hv.le]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [neg_mul, inv_mul_cancel₀ hnR, Real.rpow_neg_one]

theorem normalization_factor_cancel (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    (v ^ (-(n : ℝ)⁻¹)) ^ (n - 1) * v ^ (1 - (n : ℝ)⁻¹) = 1 := by
  rw [← Real.rpow_mul_natCast hv.le, ← Real.rpow_add hv]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hexp : -(n : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ) + (1 - (n : ℝ)⁻¹) = 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  rw [hexp, Real.rpow_zero]

/-- Every positive-volume grid has an actual unit-volume rescaling. -/
theorem volume_normalized_realize (hn : 0 < n) (A : Finset G.Index)
    (hv : 0 < (volume (G.realize A)).toReal) :
    volume ((G.scale ((volume (G.realize A)).toReal ^ (-(n : ℝ)⁻¹))
      (Real.rpow_pos_of_pos hv _)).realize A) = 1 := by
  apply (ENNReal.toReal_eq_one_iff _).mp
  rw [G.volume_realize_scale_real, normalization_factor_pow hn hv,
    inv_mul_cancel₀ hv.ne']

/-- Exact rescaling transfers a unit-volume Wulff bound to arbitrary
positive-volume grid sets. The only hypothesis is the unit-volume bound
in the same dimension. -/
theorem face_wulff_of_unit (hn : 0 < n)
    (hunit : ∀ (H : RectangularGrid n) (B : Finset H.Index),
      volume (H.realize B) = 1 → (n : ℝ) ≤ H.facePerimeter B)
    (A : Finset G.Index) (hv : 0 < (volume (G.realize A)).toReal) :
    (n : ℝ) * (volume (G.realize A)).toReal ^ (1 - (n : ℝ)⁻¹) ≤
      G.facePerimeter A := by
  let v := (volume (G.realize A)).toReal
  have hc : 0 < v ^ (-(n : ℝ)⁻¹) := Real.rpow_pos_of_pos hv _
  have hu := hunit (G.scale (v ^ (-(n : ℝ)⁻¹)) hc) A
    (G.volume_normalized_realize hn A hv)
  rw [G.facePerimeter_scale] at hu
  have hh := mul_le_mul_of_nonneg_right hu
    (Real.rpow_pos_of_pos hv (1 - (n : ℝ)⁻¹)).le
  have hcancel := normalization_factor_cancel hn hv
  calc
    (n : ℝ) * v ^ (1 - (n : ℝ)⁻¹) ≤
        ((v ^ (-(n : ℝ)⁻¹)) ^ (n - 1) * G.facePerimeter A) *
          v ^ (1 - (n : ℝ)⁻¹) := hh
    _ = G.facePerimeter A := by
      calc
        _ = ((v ^ (-(n : ℝ)⁻¹)) ^ (n - 1) * v ^ (1 - (n : ℝ)⁻¹)) *
            G.facePerimeter A := by ring
        _ = _ := by rw [hcancel, one_mul]

end CubeWulffV2.RectangularGrid
