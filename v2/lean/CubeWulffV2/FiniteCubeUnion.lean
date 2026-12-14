module

public import CubeWulffV2.GridAveraging
public import CubeWulffV2.SetScaling

@[expose] public section

namespace CubeWulffV2

open Set

/-- An actual finite union of translates of a common open, axis-aligned cube.
The side length may depend on the set and the centers may be empty. -/
def IsFiniteCubeUnion {n : ℕ} (F : Set (Space n)) : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∃ centers : Finset (Space n), F = ⋃ z ∈ centers, scaledCube n h z

theorem RectangularGrid.isFiniteCubeUnion_uniform_realize {n m : ℕ} {h : ℝ}
    (hh : 0 < h) (origin : Space n) (A : Finset (uniform n m h hh origin).Index) :
    IsFiniteCubeUnion ((uniform n m h hh origin).realize A) := by
  classical
  let G := uniform n m h hh origin
  let center (a : G.Index) : Space n := fun i => G.lower a i + h / 2
  have hcell (a : G.Index) : G.cell a = scaledCube n h (center a) := by
    unfold cell scaledCube
    congr 1
    funext i
    have hw := uniform_width m h hh origin a i
    change G.upper a i - G.lower a i = h at hw
    change Ioo (G.lower a i) (G.upper a i) = Ioo (G.lower a i + h / 2 - h / 2) (G.lower a i + h / 2 + h / 2)
    congr 1 <;> linarith
  refine ⟨h, hh, A.image center, ?_⟩
  change (⋃ a ∈ A, G.cell a) = _
  rw [Finset.set_biUnion_finset_image]
  exact iUnion_congr fun a => iUnion_congr fun _ => hcell a

theorem IsFiniteCubeUnion.dilateSet {n : ℕ} {F : Set (Space n)} (hF : IsFiniteCubeUnion F)
    {c : ℝ} (hc : 0 < c) : IsFiniteCubeUnion (CubeWulffV2.dilateSet c F) := by
  classical
  obtain ⟨h, hh, S, rfl⟩ := hF
  let scaledCenter := fun z : Space n => fun i => c * z i
  refine ⟨c * h, mul_pos hc hh, S.image scaledCenter, ?_⟩
  have hpre : CubeWulffV2.dilateSet c (⋃ z ∈ S, scaledCube n h z) =
      ⋃ z ∈ S, CubeWulffV2.dilateSet c (scaledCube n h z) := by
    simp [CubeWulffV2.dilateSet, Set.preimage_iUnion]
  rw [hpre]
  simp [dilateSet_scaledCube hc, scaledCenter]

end CubeWulffV2
