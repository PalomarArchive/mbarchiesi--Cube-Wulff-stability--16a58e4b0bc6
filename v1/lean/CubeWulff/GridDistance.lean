module

public import CubeWulff.GridHorizontal

@[expose] public section

/-! Exact symmetric-difference slicing and layer masks for actual grid sets.
These identify the finite anchor estimates with geometric distances. -/

namespace CubeWulff.RectangularGrid

open MeasureTheory
open scoped symmDiff

variable {n : ℕ} (G : RectangularGrid (n + 1))

theorem layerOccupancy_symmDiff (A B : Finset G.Index) (j : G.LayerIndex) :
    G.layerOccupancy (A ∆ B) j = G.layerOccupancy A j ∆ G.layerOccupancy B j := by
  classical
  ext b
  simp only [G.mem_layerOccupancy, Finset.mem_symmDiff]

theorem symmetricDifference_eq_slices (A B : Finset G.Index) :
    (volume (G.realize A ∆ G.realize B)).toReal =
      ∑ j : G.LayerIndex, G.layerWidth j *
        (volume ((G.baseGrid).realize (G.layerOccupancy A j) ∆
          (G.baseGrid).realize (G.layerOccupancy B j))).toReal := by
  rw [← G.realize_symmDiff, G.volume_realize_slices]
  apply Finset.sum_congr rfl
  intro j _
  rw [G.sectionMass_eq_baseVolume, G.layerOccupancy_symmDiff,
    (G.baseGrid).realize_symmDiff]

theorem section_symmetricDifference_eq_fiberDistance (A : Finset G.Index)
    (i j : G.LayerIndex) :
    (volume ((G.baseGrid).realize (G.layerOccupancy A i) ∆
      (G.baseGrid).realize (G.layerOccupancy A j))).toReal =
      GridFibers.sectionDistance G.baseMass (G.fiber A) i.val j.val := by
  classical
  rw [(G.baseGrid).symmetricDifference_eq_sum]
  have hrewrite : (∑ b ∈ G.layerOccupancy A i ∆ G.layerOccupancy A j,
      (G.baseGrid).cellMass b) =
      ∑ b : G.BaseIndex,
        if b ∈ G.layerOccupancy A i ∆ G.layerOccupancy A j then G.baseMass b else 0 := by
    simp [baseGrid_cellMass]
  rw [hrewrite]
  unfold GridFibers.sectionDistance GridFibers.occupiedAt
  apply Finset.sum_congr rfl
  intro b _
  rw [G.fiber_getD, G.fiber_getD]
  by_cases hi : G.join b i ∈ A <;> by_cases hj : G.join b j ∈ A <;>
    simp [Finset.mem_symmDiff, G.mem_layerOccupancy, hi, hj]

noncomputable def maskLayers (B : Finset G.BaseIndex) (J : Finset G.LayerIndex) :
    Finset G.Index := by
  classical
  exact Finset.univ.filter (fun a => Fin.init a ∈ B ∧ a (Fin.last n) ∈ J)

theorem mem_maskLayers_join (B : Finset G.BaseIndex) (J : Finset G.LayerIndex)
    (b : G.BaseIndex) (j : G.LayerIndex) :
    G.join b j ∈ G.maskLayers B J ↔ b ∈ B ∧ j ∈ J := by
  classical
  simp [maskLayers, join]

theorem layerOccupancy_maskLayers (B : Finset G.BaseIndex) (J : Finset G.LayerIndex)
    (j : G.LayerIndex) :
    G.layerOccupancy (G.maskLayers B J) j = if j ∈ J then B else ∅ := by
  classical
  ext b
  rw [G.mem_layerOccupancy, G.mem_maskLayers_join]
  by_cases hj : j ∈ J <;> simp [hj]

/-- Exact mismatch with a fixed base repeated on selected layers. -/
theorem symmetricDifference_maskLayers (A : Finset G.Index)
    (B : Finset G.BaseIndex) (J : Finset G.LayerIndex) :
    (volume (G.realize A ∆ G.realize (G.maskLayers B J))).toReal =
      (∑ j ∈ J, G.layerWidth j *
        (volume ((G.baseGrid).realize (G.layerOccupancy A j) ∆
          (G.baseGrid).realize B)).toReal) +
      ∑ j ∈ Finset.univ \ J, G.layerWidth j * G.sectionMass A j := by
  classical
  rw [G.symmetricDifference_eq_slices]
  have hterm (j : G.LayerIndex) :
      G.layerWidth j * (volume ((G.baseGrid).realize (G.layerOccupancy A j) ∆
        (G.baseGrid).realize (G.layerOccupancy (G.maskLayers B J) j))).toReal =
      if j ∈ J then G.layerWidth j *
        (volume ((G.baseGrid).realize (G.layerOccupancy A j) ∆
          (G.baseGrid).realize B)).toReal else G.layerWidth j * G.sectionMass A j := by
    rw [G.layerOccupancy_maskLayers]
    by_cases hj : j ∈ J
    · simp only [ite_eq_left hj]
    · simp only [ite_eq_right hj]
      have hempty : (G.baseGrid).realize (∅ : Finset G.BaseIndex) = ∅ := by
        simp [realize]
      rw [hempty, Set.symmDiff_def]
      simp only [Set.sdiff_empty, Set.empty_sdiff, Set.union_empty]
      rw [← G.sectionMass_eq_baseVolume]
  simp_rw [hterm]
  rw [Finset.sum_ite]
  have hJ : Finset.univ.filter (fun j : G.LayerIndex => j ∈ J) = J := by ext j; simp
  have hnotJ : Finset.univ.filter (fun j : G.LayerIndex => j ∉ J) = Finset.univ \ J := by
    ext j; simp
  rw [hJ, hnotJ]

/-- The finite profile estimate bounds an actual symmetric-difference
distance to the mask with the anchor base. -/
theorem symmetricDifference_anchorMask_le (A : Finset G.Index)
    (jstar : G.LayerIndex) (J : Finset G.LayerIndex) :
    (volume (G.realize A ∆
      G.realize (G.maskLayers (G.layerOccupancy A jstar) J))).toReal ≤
      (∑ j ∈ J, G.layerWidth j *
        (G.sectionMass A jstar - G.sectionMass A j +
          2 * (GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar))) +
      ∑ j ∈ Finset.univ \ J, G.layerWidth j * G.sectionMass A j := by
  rw [G.symmetricDifference_maskLayers]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (G.layerWidth_pos j).le
  rw [symmDiff_comm, G.section_symmetricDifference_eq_fiberDistance]
  have h := GridFibers.sectionDistance_le_sigma G.baseMass (fun b => G.baseMass_nonneg b)
    (G.fiber A) jstar.val j.val
    (G.sectionMass_eq_fiberMass A jstar).symm rfl
  rwa [← G.sectionMass_eq_fiberMass A j] at h

theorem volume_maskLayers_real (B : Finset G.BaseIndex) (J : Finset G.LayerIndex) :
    (volume (G.realize (G.maskLayers B J))).toReal =
      (∑ j ∈ J, G.layerWidth j) * (volume ((G.baseGrid).realize B)).toReal := by
  classical
  rw [G.volume_realize_slices]
  have hterm (j : G.LayerIndex) :
      G.layerWidth j * G.sectionMass (G.maskLayers B J) j =
      if j ∈ J then G.layerWidth j * (volume ((G.baseGrid).realize B)).toReal else 0 := by
    rw [G.sectionMass_eq_baseVolume, G.layerOccupancy_maskLayers]
    by_cases hj : j ∈ J
    · simp only [ite_eq_left hj]
    · simp [hj, realize]
  simp_rw [hterm]
  simp [Finset.sum_mul]

end CubeWulff.RectangularGrid
