module

public import CubeWulff.BoxUnionGridPrism
public import CubeWulff.GridPrismStability
public import CubeWulff.AsymmetryAE
import CubeWulff.GridOneDimensional
import CubeWulff.GridPerimeterEquality
import CubeWulff.PerimeterScaling

@[expose] public section

/-! The distributional prism step for arbitrary finite unions of boxes. -/

namespace CubeWulff

open MeasureTheory Set

/-- The two endpoint slices can be included in a prism without changing it a.e. -/
theorem prism_ae_closed_interval {m : ℕ} (R : Set (Space m)) (a b : ℝ) :
    CubeWulff.prism m R a b =ᵐ[volume]
      {x | x (Fin.last m) ∈ Icc a b ∧ (fun i => x i.castSucc) ∈ R} := by
  have hprod : (Ioo a b ×ˢ R) =ᵐ[volume] (Icc a b ×ˢ R) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Filter.EventuallyEq.rfl
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ)
    (Fin.last m)).quasiMeasurePreserving.ae_eq_comp hprod
  filter_upwards [h] with x hx
  change (x (Fin.last m) ∈ Ioo a b ∧ Fin.init x ∈ R) =
    (x (Fin.last m) ∈ Icc a b ∧ Fin.init x ∈ R)
  simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove] using hx

/-- The normalized base deficit contributes with weight `p ^ (-(m : ℝ)⁻¹)` to the
unit-volume prism deficit. The remaining term depends only on the aspect ratio. -/
theorem IsFiniteBoxUnion.unit_prism_deficit {m : ℕ} (hm : 0 < m) {R : Set (Space m)}
    (hR : IsFiniteBoxUnion R) {p : ℝ} (hp : 0 < p) (hvol : (volume R).toReal = p) :
    deficit (CubeWulff.prism m R 0 p⁻¹) =
      prismNumericalDeficit m p (deficit (CubeWulff.dilateSet (p ^ (-(m : ℝ)⁻¹)) R)) := by
  rw [deficit, deficit, hR.perimeter_prism (inv_pos.mpr hp),
    perimeter_dilateSet hm (Real.rpow_pos_of_pos hp _),
    RectangularGrid.prismNumericalDeficit_grid hm hp, sub_zero, hvol, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, mul_comm (perimeter R) p⁻¹]

private theorem IsFiniteBoxUnion.prism_stability_of_grid {m : ℕ} {R : Set (Space m)}
    (hR : IsFiniteBoxUnion R) {p K : ℝ} (hp : 0 < p) (hvol : (volume R).toReal = p)
    (hgrid : ∀ (G : RectangularGrid m) (A : Finset G.Index),
      (volume (G.realize A)).toReal = p →
      alpha (m + 1) (CubeWulff.prism m (G.realize A) 0 p⁻¹) ^ 2 ≤
        K * (G.facePerimeter A / p + p - ((m : ℝ) + 1))) :
    alpha (m + 1) (CubeWulff.prism m R 0 p⁻¹) ^ 2 ≤ K * deficit (CubeWulff.prism m R 0 p⁻¹) := by
  obtain ⟨G, A, hA⟩ := hR.exists_grid_realization
  have hAvol : (volume (G.realize A)).toReal = p := (congrArg ENNReal.toReal (measure_congr hA)).trans hvol
  have hprism := prism_congr_ae (G.measurableSet_realize A).nullMeasurableSet
    hR.measurableSet.nullMeasurableSet hA 0 p⁻¹
  have hper : G.facePerimeter A = perimeter R :=
    (G.perimeter_realize_eq_facePerimeter A).symm.trans (perimeter_congr_ae hA)
  have hh := hgrid G A hAvol
  rw [alpha_eq_of_ae_eq hprism, hper] at hh
  rw [deficit, hR.perimeter_prism (inv_pos.mpr hp), sub_zero, hvol, Nat.cast_add, Nat.cast_one,
    mul_comm p⁻¹, ← div_eq_mul_inv]
  exact hh

/-- The one-dimensional base case of the prism estimate uses the grid interval theorem. -/
theorem IsFiniteBoxUnion.prism_stability_one {R : Set (Space 1)} (hR : IsFiniteBoxUnion R)
    {p : ℝ} (hp : 0 < p) (hvol : (volume R).toReal = p) :
    alpha 2 (CubeWulff.prism 1 R 0 p⁻¹) ^ 2 ≤ 144 * deficit (CubeWulff.prism 1 R 0 p⁻¹) := by
  apply hR.prism_stability_of_grid hp hvol
  intro G A hAvol
  have h := G.grid_prism_stability_dim_one A
    (fun H B hB => H.alpha_sq_le_four_face_deficit_one B hB) hp hAvol
  norm_num at h ⊢
  exact h

/-- The prism estimate from the dimension-`m` stability inequality for unit-volume box unions. -/
theorem IsFiniteBoxUnion.prism_stability {m : ℕ} (hm : 2 ≤ m)
    (hbase : ∀ F : Set (Space m), IsFiniteBoxUnion F → volume F = 1 →
      alpha m F ^ 2 ≤ 72 * (m : ℝ) * deficit F)
    {R : Set (Space m)} (hR : IsFiniteBoxUnion R)
    {p : ℝ} (hp : 0 < p) (hvol : (volume R).toReal = p) :
    alpha (m + 1) (CubeWulff.prism m R 0 p⁻¹) ^ 2 ≤
      72 * ((m : ℝ) + 1) * deficit (CubeWulff.prism m R 0 p⁻¹) := by
  apply hR.prism_stability_of_grid hp hvol
  intro G A hAvol
  apply G.grid_prism_stability_inductive A hm _ hp hAvol
  intro H B hB
  simpa only [deficit, H.perimeter_realize_eq_facePerimeter] using
    hbase (H.realize B) (H.isFiniteBoxUnion_realize B) hB

end CubeWulff
