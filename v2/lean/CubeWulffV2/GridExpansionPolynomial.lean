module

public import CubeWulffV2.RectangularGrid
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace CubeWulffV2.RectangularGrid

open MeasureTheory

variable {n : ℕ} (G : RectangularGrid n)

/-- Sum of expanded cell volumes with the slabs on occupied adjoining faces removed. -/
noncomputable def expansionVolumeUpper (A : Finset G.Index) (r : ℝ) : ℝ := by
  classical
  exact (∑ a ∈ A, ∏ i, (G.width a i + r)) - r / 2 *
    ∑ a ∈ A, ∑ i : Fin n, G.faceArea a i *
      ((if ∃ b ∈ A, G.Next a b i then (1 : ℝ) else 0) +
       (if ∃ b ∈ A, G.Next b a i then 1 else 0))

theorem expansionVolumeUpper_zero (A : Finset G.Index) :
    G.expansionVolumeUpper A 0 = (volume (G.realize A)).toReal := by
  simp [expansionVolumeUpper, G.volume_realize_real, cellMass]

/-- The linear coefficient counts each exposed face with weight one half. -/
theorem hasDerivAt_expansionVolumeUpper (A : Finset G.Index) :
    HasDerivAt (G.expansionVolumeUpper A) (G.facePerimeter A) 0 := by
  classical
  let adj (a : G.Index) (i : Fin n) : ℝ :=
    (if ∃ b ∈ A, G.Next a b i then 1 else 0) + (if ∃ b ∈ A, G.Next b a i then 1 else 0)
  let S := ∑ a ∈ A, ∑ i : Fin n, G.faceArea a i * adj a i
  have hcell (a : G.Index) :
      HasDerivAt (fun r : ℝ => ∏ i, (G.width a i + r)) (∑ i, G.faceArea a i) 0 := by
    simpa [faceArea] using (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => (hasDerivAt_id (0 : ℝ)).const_add (G.width a i)))
  have hsum := HasDerivAt.fun_sum (u := A) (fun a _ => hcell a)
  have hder := hsum.sub (((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const S)
  convert hder using 1
  · rfl
  have hface (a : G.Index) (i : Fin n) :
      G.faceArea a i * ((if ∃ b ∈ A, G.Next a b i then 0 else 1) +
        (if ∃ b ∈ A, G.Next b a i then 0 else 1)) =
      2 * G.faceArea a i - G.faceArea a i * adj a i := by
    unfold adj
    split_ifs <;> ring
  simp only [facePerimeter, hface, Finset.sum_sub_distrib, ← Finset.mul_sum, S]
  ring

end CubeWulffV2.RectangularGrid
