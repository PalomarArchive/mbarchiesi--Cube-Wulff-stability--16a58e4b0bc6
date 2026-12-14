module

public import CubeWulffV2.BoxGeometry
public import CubeWulffV2.GridPerimeterEquality

@[expose] public section

namespace CubeWulffV2

open Finset

/-- A single rectangular grid cell with the given positive side lengths. -/
private noncomputable def centeredBoxGrid {n : ℕ} (ℓ : Fin n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) : RectangularGrid n where
  count := fun _ => 1
  cut := fun i j => if j = 0 then -(ℓ i / 2) else ℓ i / 2
  increasing := by
    intro i a b hab
    have ha : a = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hb : b ≠ 0 := by omega
    simp only [ite_eq_left ha, ite_eq_right hb]
    linarith [hℓ i]

/-- The anisotropic perimeter of a centered open box is its sum of cross-sectional areas. -/
theorem perimeter_centeredBox_eq_sum_products (n : ℕ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    perimeter (centeredBox n ℓ) = ∑ i : Fin n, ∏ j ∈ univ.erase i, ℓ j := by
  classical
  let G := centeredBoxGrid ℓ hℓ
  let a : G.Index := fun _ => (0 : Fin 1)
  have hlo (i : Fin n) : G.lower a i = -(ℓ i / 2) := by
    simp [G, a, RectangularGrid.lower, centeredBoxGrid]
  have hhi (i : Fin n) : G.upper a i = ℓ i / 2 := by
    simp [G, a, RectangularGrid.upper, centeredBoxGrid]
  have hwidth (i : Fin n) : G.width a i = ℓ i := by
    rw [RectangularGrid.width, hlo, hhi]
    ring
  have hbox : G.realize {a} = centeredBox n ℓ := by
    rw [RectangularGrid.realize, centeredBox_eq_pi]
    simp [RectangularGrid.cell, hlo, hhi]
  have hnext (i : Fin n) : ¬ G.Next a a i := by
    intro h
    exact Nat.succ_ne_self _ h.1
  rw [← hbox, G.perimeter_realize_eq_facePerimeter, RectangularGrid.facePerimeter]
  simp only [sum_singleton, mem_singleton, exists_eq_left, hnext, ↓reduceIte]
  unfold RectangularGrid.faceArea
  simp_rw [hwidth]
  rw [← sum_mul]
  ring

/-- For a unit-volume box, the cross-sectional areas are the reciprocals of the lengths. -/
theorem perimeter_centeredBox_eq_sum_inv (n : ℕ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (hprod : ∏ i, ℓ i = 1) :
    perimeter (centeredBox n ℓ) = ∑ i, (ℓ i)⁻¹ := by
  rw [perimeter_centeredBox_eq_sum_products n ℓ hℓ]
  apply sum_congr rfl
  intro i _
  have hp := mul_prod_erase univ ℓ (mem_univ i)
  rw [hprod] at hp
  exact ((mul_eq_one_iff_inv_eq₀ (hℓ i).ne').mp hp).symm

end CubeWulffV2
