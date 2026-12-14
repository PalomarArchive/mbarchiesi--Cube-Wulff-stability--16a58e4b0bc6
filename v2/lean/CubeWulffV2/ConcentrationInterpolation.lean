module

public import CubeWulffV2.ConcentrationGeometry
public import CubeWulffV2.PerimeterScaling

@[expose] public section

/-! Positive dilations convert cube expansions into weighted Minkowski sums. -/

namespace CubeWulffV2

open Set
open scoped Pointwise

theorem scaledCube_zero_eq_smul {n : ℕ} {r : ℝ} (hr : 0 < r) :
    scaledCube n r 0 = r • cube n := by
  have hcube : scaledCube n 1 0 = cube n := by
    rw [scaledCube_one]
    ext x
    simp [translatedCube]
  have hz : (fun _ : Fin n => (0 : ℝ)) = (0 : Space n) := by ext; simp
  simpa [hcube, dilateSet_eq_smul hr, hz] using (dilateSet_scaledCube (n := n) hr 1 0).symm

/-- A positive dilation of an expansion is a weighted Minkowski sum. -/
theorem dilate_cubeExpansion {n : ℕ} (E : Set (Space n)) {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) :
    dilateSet d (cubeExpansion n E r) = d • E + (d * r) • cube n := by
  rw [dilateSet_eq_smul hd, cubeExpansion, scaledCube_zero_eq_smul hr]
  ext x
  constructor
  · rintro ⟨_, ⟨e, he, _, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    exact ⟨d • e, ⟨e, he, rfl⟩, (d * r) • q, ⟨q, hq, rfl⟩, by simp only [smul_add, smul_smul]⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨e + r • q, ⟨e, he, r • q, ⟨q, hq, rfl⟩, rfl⟩, by simp only [smul_add, smul_smul]⟩

end CubeWulffV2
