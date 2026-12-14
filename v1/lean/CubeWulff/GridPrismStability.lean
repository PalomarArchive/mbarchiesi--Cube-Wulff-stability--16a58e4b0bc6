module

public import CubeWulff.PrismGeometry
public import CubeWulff.Prism
public import CubeWulff.GridWulff
public import CubeWulff.SetScaling

@[expose] public section

/-! Stability of actual unit-height prisms over occupied rectangular grids. -/

namespace CubeWulff
namespace RectangularGrid

open MeasureTheory

variable {m : ℕ} (G : RectangularGrid m) (A : Finset G.Index)

private theorem prism_base_volume (p : ℝ)
    (hp : (volume (G.realize A)).toReal = p) :
    volume (G.realize A) = ENNReal.ofReal p := by
  rw [← hp, ENNReal.ofReal_toReal (G.volume_realize_ne_top A)]

theorem alpha_grid_prism_le_normalized (hm : 0 < m)
    (p : ℝ) (hp : 0 < p)
    (hvol : (volume (G.realize A)).toReal = p) :
    alpha (m + 1) (prism m (G.realize A) 0 p⁻¹) ≤
      alpha m ((G.scale (p ^ (-(m : ℝ)⁻¹))
        (Real.rpow_pos_of_pos hp _)).realize A) + beta p := by
  have hgeom := alpha_unit_prism_le_normalizedBase m hm (G.realize A)
    (G.measurableSet_realize A).nullMeasurableSet p hp
    (G.prism_base_volume A p hvol)
  have hc : (p ^ ((1 : ℝ) / (m : ℝ)))⁻¹ = p ^ (-(m : ℝ)⁻¹) := by
    rw [one_div, Real.rpow_neg hp.le]
  rw [hc, ← G.realize_scale_eq_dilateSet (Real.rpow_pos_of_pos hp _)] at hgeom
  exact hgeom

theorem prismNumericalDeficit_grid (hm : 0 < m) {p : ℝ} (hp : 0 < p)
    (q : ℝ) :
    prismNumericalDeficit m p
      ((p ^ (-(m : ℝ)⁻¹)) ^ (m - 1) * q - (m : ℝ)) =
      q / p + p - ((m : ℝ) + 1) := by
  let c := p ^ (-(m : ℝ)⁻¹)
  have hcpow : c ^ m = p⁻¹ := normalization_factor_pow hm hp
  have hc : (p ^ ((1 : ℝ) / (m : ℝ)))⁻¹ = c := by
    dsimp [c]
    rw [one_div, Real.rpow_neg hp.le]
  have hprod : c ^ (m - 1) * c = p⁻¹ := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), hcpow]
  change (c ^ (m - 1) * q - (m : ℝ)) /
    p ^ ((1 : ℝ) / (m : ℝ)) +
    ((m : ℝ) * p ^ (-(1 : ℝ) / (m : ℝ)) + p - (m : ℝ) - 1) = _
  rw [div_eq_mul_inv, hc]
  have hcexp : p ^ (-(1 : ℝ) / (m : ℝ)) = c := by
    congr 1
    ring
  rw [hcexp]
  calc
    (c ^ (m - 1) * q - (m : ℝ)) * c +
        ((m : ℝ) * c + p - (m : ℝ) - 1) =
        (c ^ (m - 1) * c) * q + p - ((m : ℝ) + 1) := by ring
    _ = _ := by rw [hprod]; ring

/-- The geometric prism step for an actual occupied grid base. The hypotheses
are precisely a lower-dimensional unit-grid estimate and the scalar margin. -/
theorem grid_prism_stability (hm : 0 < m) {K : ℝ} (hK : 0 < K)
    (hbase : ∀ (H : RectangularGrid m) (B : Finset H.Index),
      volume (H.realize B) = 1 →
      alpha m (H.realize B) ^ 2 ≤ K * (H.facePerimeter B - (m : ℝ)))
    (hmargin : ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 2 →
      K * p ^ ((1 : ℝ) / (m : ℝ)) + 8 ≤ 72 * ((m : ℝ) + 1))
    {p : ℝ} (hp : 0 < p)
    (hvol : (volume (G.realize A)).toReal = p) :
    alpha (m + 1) (prism m (G.realize A) 0 p⁻¹) ^ 2 ≤
      72 * ((m : ℝ) + 1) *
        (G.facePerimeter A / p + p - ((m : ℝ) + 1)) := by
  subst p
  let p := (volume (G.realize A)).toReal
  have hvol : (volume (G.realize A)).toReal = p := rfl
  let c := p ^ (-(m : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos hp _
  let H := G.scale c hc
  have hHvol : volume (H.realize A) = 1 := by
    simpa [H, c] using G.volume_normalized_realize hm A hp
  let d := H.facePerimeter A - (m : ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr (facePerimeter_ge_dim (by omega) H A hHvol)
  let a := alpha m (H.realize A)
  let α := alpha (m + 1) (prism m (G.realize A) 0 p⁻¹)
  have hPvol : volume (prism m (G.realize A) 0 p⁻¹) = 1 := by
    rw [volume_prism m _ 0 p⁻¹ (G.measurableSet_realize A).nullMeasurableSet,
      G.prism_base_volume A p hvol]
    simp only [sub_zero]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    norm_num
  have hα : 0 ≤ α := alpha_nonneg (m + 1) _
  have hα₂ : α ≤ 2 := alpha_le_two (m + 1) hPvol
  have ha : 0 ≤ a := alpha_nonneg m _
  have hb : a ^ 2 ≤ K * d := hbase H A hHvol
  have ht : α ≤ a + beta p := G.alpha_grid_prism_le_normalized A hm p hp hvol
  have hnum := prism_numerical_bound (by omega : 1 ≤ m) hp hd ha hα hα₂
    hK hb ht (hmargin p)
  dsimp [d, H, c] at hnum
  rw [G.facePerimeter_scale] at hnum
  rw [prismNumericalDeficit_grid hm hp] at hnum
  exact hnum

theorem grid_prism_stability_dim_one (G : RectangularGrid 1)
    (A : Finset G.Index)
    (hbase : ∀ (H : RectangularGrid 1) (B : Finset H.Index),
      volume (H.realize B) = 1 →
      alpha 1 (H.realize B) ^ 2 ≤ 4 * (H.facePerimeter B - 1))
    {p : ℝ} (hp : 0 < p) (hvol : (volume (G.realize A)).toReal = p) :
    alpha 2 (prism 1 (G.realize A) 0 p⁻¹) ^ 2 ≤
      144 * (G.facePerimeter A / p + p - 2) := by
  have hh := G.grid_prism_stability A (by omega : 0 < 1)
    (show (0 : ℝ) < 4 by norm_num) (by simpa using hbase) (by
      intro p hhalf hp2
      norm_num at *
      nlinarith) hp hvol
  convert hh using 1
  norm_num

theorem grid_prism_stability_inductive (hm : 2 ≤ m)
    (hbase : ∀ (H : RectangularGrid m) (B : Finset H.Index),
      volume (H.realize B) = 1 →
      alpha m (H.realize B) ^ 2 ≤
        (72 * (m : ℝ)) * (H.facePerimeter B - (m : ℝ)))
    {p : ℝ} (hp : 0 < p) (hvol : (volume (G.realize A)).toReal = p) :
    alpha (m + 1) (prism m (G.realize A) 0 p⁻¹) ^ 2 ≤
      72 * ((m : ℝ) + 1) *
        (G.facePerimeter A / p + p - ((m : ℝ) + 1)) := by
  apply G.grid_prism_stability A (by omega : 0 < m)
    (show 0 < 72 * (m : ℝ) by positivity) hbase ?_ hp hvol
  intro p hhalf hp2
  have hp : 0 < p := by linarith
  have hr := Real.rpow_le_rpow (le_of_lt hp) hp2
    (show 0 ≤ (1 : ℝ) / (m : ℝ) by positivity)
  have hmul := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 72 * (m : ℝ) by positivity)
  have hmargin := margin_lower hm
  have hnumeric := margin_numeric
  nlinarith

end RectangularGrid
end CubeWulff
