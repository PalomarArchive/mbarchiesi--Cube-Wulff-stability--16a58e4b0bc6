module

public import CubeWulff.GridDistance
public import CubeWulff.GridDeficit
public import CubeWulff.Anchor

@[expose] public section

/-! The high-section hull and anchor mismatch for actual finite grid unions. -/

namespace CubeWulff.RectangularGrid

open MeasureTheory
open scoped symmDiff

variable {n : ℕ} (G : RectangularGrid (n + 1))

noncomputable def highLayers (A : Finset G.Index) (M : ℝ) : Finset G.LayerIndex := by
  classical
  exact Finset.univ.filter fun j => ∃ i k : G.LayerIndex,
    i ≤ j ∧ j ≤ k ∧ 3 * M / 4 < G.sectionMass A i ∧
      3 * M / 4 < G.sectionMass A k

theorem mem_highLayers (A : Finset G.Index) (M : ℝ) (j : G.LayerIndex) :
    j ∈ G.highLayers A M ↔ ∃ i k : G.LayerIndex,
      i ≤ j ∧ j ≤ k ∧ 3 * M / 4 < G.sectionMass A i ∧
        3 * M / 4 < G.sectionMass A k := by
  classical
  simp [highLayers]

theorem highLayers_order_convex (A : Finset G.Index) (M : ℝ)
    {i j k : G.LayerIndex} (hi : i ∈ G.highLayers A M)
    (hk : k ∈ G.highLayers A M) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ G.highLayers A M := by
  obtain ⟨a, b, hai, _, ha, _⟩ := (G.mem_highLayers A M i).mp hi
  obtain ⟨c, d, _, hkd, _, hd⟩ := (G.mem_highLayers A M k).mp hk
  exact (G.mem_highLayers A M j).mpr ⟨a, d, hai.trans hij, hjk.trans hkd, ha, hd⟩

theorem anchor_mem_highLayers (A : Finset G.Index) (jstar : G.LayerIndex)
    (hM : 0 < G.sectionMass A jstar) :
    jstar ∈ G.highLayers A (G.sectionMass A jstar) := by
  exact (G.mem_highLayers _ _ _).mpr ⟨jstar, jstar, le_rfl, le_rfl, by linarith,
    by linarith⟩

theorem sectionMass_le_outside_highLayers (A : Finset G.Index) (M : ℝ)
    {j : G.LayerIndex} (hj : j ∉ G.highLayers A M) :
    G.sectionMass A j ≤ 3 * M / 4 := by
  by_contra hp
  exact hj ((G.mem_highLayers A M j).mpr
    ⟨j, j, le_rfl, le_rfl, lt_of_not_ge hp, lt_of_not_ge hp⟩)

theorem sectionMass_ge_inside_highLayers (A : Finset G.Index) (jstar : G.LayerIndex)
    (hσ : GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
      G.sectionMass A jstar ≤ G.sectionMass A jstar / 8)
    {j : G.LayerIndex} (hj : j ∈ G.highLayers A (G.sectionMass A jstar)) :
    G.sectionMass A jstar / 4 ≤ G.sectionMass A j := by
  obtain ⟨i, k, hij, hjk, hi, hk⟩ := (G.mem_highLayers _ _ _).mp hj
  have hU := GridFibers.unionMass_le_verticalPerimeter G.baseMass
    (fun b => G.baseMass_nonneg b) (G.fiber A)
  have hbad := (GridFibers.anchor_exceptional_controls G.baseMass
    (fun b => G.baseMass_nonneg b) (G.fiber A) jstar.val).2
  rw [← G.sectionMass_eq_fiberMass A jstar] at hbad
  have h := GridFibers.high_endpoints_hull G.baseMass
    (fun b => G.baseMass_nonneg b) (G.fiber A)
    (show i.val ≤ j.val from hij) (show j.val ≤ k.val from hjk)
    (show GridFibers.unionMass G.baseMass (G.fiber A) ≤ G.sectionMass A jstar +
      (GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar) by
      linarith)
    hbad
    (by rwa [← G.sectionMass_eq_fiberMass A i])
    (by rwa [← G.sectionMass_eq_fiberMass A k])
  rw [← G.sectionMass_eq_fiberMass A j] at h
  linarith

/-- The mismatch to the high-layer mask plus its exact volume correction.
All terms on the left are measures of the concrete grid sets. -/
theorem anchorMask_distance_with_volume_correction (A : Finset G.Index)
    (jstar : G.LayerIndex) (hvol : volume (G.realize A) = 1)
    (hM : 0 < G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar)
    (hσ : GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
      G.sectionMass A jstar ≤ G.sectionMass A jstar / 8) :
    let M := G.sectionMass A jstar
    let J := G.highLayers A M
    let B := G.maskLayers (G.layerOccupancy A jstar) J
    (volume (G.realize A ∆ G.realize B)).toReal +
      |(volume (G.realize B)).toReal - 1| ≤
      16 * (GridFibers.verticalPerimeter G.baseMass (G.fiber A) - M +
        ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
          (M - G.sectionMass A j)) / M := by
  classical
  dsimp only
  have hb := Anchor.weighted_mismatch_with_resizing
    (Finset.univ : Finset G.LayerIndex) (G.highLayers A (G.sectionMass A jstar))
    G.layerWidth (G.sectionMass A) (G.sectionMass A jstar)
    (∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
      (G.sectionMass A jstar - G.sectionMass A j))
    (GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar)
    (Finset.subset_univ _) hM (G.vertical_excess_nonneg A jstar)
    (fun j _ => (G.layerWidth_pos j).le) (fun j _ => G.sectionMass_nonneg A j)
    (fun j _ => hmax j) (by simpa using G.normalized_layer_mass A hvol)
    (by simp)
    (fun j hj => G.sectionMass_ge_inside_highLayers A jstar hσ hj)
    (fun j hj => G.sectionMass_le_outside_highLayers A _ (Finset.mem_sdiff.mp hj).2)
  have hd := G.symmetricDifference_anchorMask_le A jstar
    (G.highLayers A (G.sectionMass A jstar))
  rw [G.volume_maskLayers_real, ← G.sectionMass_eq_baseVolume A jstar]
  rw [mul_comm (∑ j ∈ G.highLayers A (G.sectionMass A jstar), G.layerWidth j)]
  exact (add_le_add_left hd _).trans hb

end CubeWulff.RectangularGrid
