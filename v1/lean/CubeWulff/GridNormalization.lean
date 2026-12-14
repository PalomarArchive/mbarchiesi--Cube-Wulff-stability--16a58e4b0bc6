module

public import CubeWulff.SetScaling
public import CubeWulff.GridReduction

@[expose] public section

/-! Reduction of the scale-invariant finite-grid target to unit-volume
grids, using the proved homogeneity of actual volumes and cube mismatch. -/

namespace CubeWulff

open MeasureTheory

def UnitGridStability : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G : RectangularGrid n) (A : Finset G.Index),
    volume (G.realize A) = 1 →
    alpha n (G.realize A) ^ 2 ≤ 72 * (n : ℝ) * (G.facePerimeter A - n)

theorem finiteGridStability_of_unit (hu : UnitGridStability) : FiniteGridStability := by
  intro n hn G A r hr hvol
  have hc : 0 < r⁻¹ := inv_pos.mpr hr
  have hnorm : volume ((G.scale r⁻¹ hc).realize A) = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [G.volume_realize_scale_real, hvol, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  have hα : alpha n ((G.scale r⁻¹ hc).realize A) =
      cubeMismatch n (G.realize A) r / r ^ n := by
    have hh := cubeMismatch_dilateSet hc (G.realize A) r
    rw [inv_mul_cancel₀ hr.ne', cubeMismatch_one,
      ← G.realize_scale_eq_dilateSet hc A] at hh
    simpa only [inv_pow, div_eq_mul_inv, mul_comm] using hh
  have hs := hu n hn (G.scale r⁻¹ hc) A hnorm
  rw [hα, G.facePerimeter_scale, inv_pow] at hs
  have hper : (r ^ (n - 1))⁻¹ * G.facePerimeter A = G.facePerimeter A / r ^ (n - 1) := by
    ring
  rw [hper, div_pow, div_le_iff₀ (sq_pos_of_pos (pow_pos hr n))] at hs
  have hpow : (r ^ n) ^ 2 = r ^ (n + 1) * r ^ (n - 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hid : 72 * (n : ℝ) * (G.facePerimeter A / r ^ (n - 1) - n) * (r ^ n) ^ 2 =
      72 * (n : ℝ) * r ^ (n + 1) * (G.facePerimeter A - n * r ^ (n - 1)) := by
    rw [hpow]
    field_simp
  rwa [hid] at hs

end CubeWulff
