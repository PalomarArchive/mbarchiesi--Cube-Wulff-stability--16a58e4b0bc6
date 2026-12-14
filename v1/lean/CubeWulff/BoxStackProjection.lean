module

public import CubeWulff.BoxStackPerimeter

@[expose] public section

namespace CubeWulff

open MeasureTheory Set

/-- Equation (15) for a prescribed finite stack. Its vertical perimeter bounds
the measure of the union of its sections, which bounds every section mass. -/
theorem boxStack_projection_bounds {m N : ℕ} (R : Fin N → Set (Space m))
    (a : Fin (N + 1) → ℝ) (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j)) :
    (volume (⋃ j, R j)).toReal ≤ (directionalVariation (boxStack R a) (Fin.last m)).toReal / 2 ∧
      ∀ j, (volume (R j)).toReal ≤ (volume (⋃ k, R k)).toReal := by
  classical
  obtain ⟨G, A, e, _, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  let B := Finset.univ.biUnion (G.layerOccupancy A)
  have hB : G.baseGrid.realize B = ⋃ j : G.LayerIndex, G.baseGrid.realize (G.layerOccupancy A j) := by
    ext x
    simp only [G.baseGrid.mem_realize, B, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_iUnion]
    grind
  have hU : G.baseGrid.realize B =ᵐ[volume] ⋃ j, R j := by
    rw [hB]
    exact (Filter.EventuallyEqSet.countable_iUnion hsec).trans
      (e.toEquiv.surjective.iUnion_comp R).eventuallyEq
  have hmem (b : G.BaseIndex) : b ∈ B ↔ true ∈ G.fiber A b := by
    simp [B, RectangularGrid.fiber, G.mem_layerOccupancy, List.mem_ofFn', Set.mem_range]
  have hmass : (volume (G.baseGrid.realize B)).toReal = GridFibers.unionMass G.baseMass (G.fiber A) := by
    rw [G.baseGrid.volume_realize_real]
    calc
      _ = ∑ b : G.BaseIndex, if b ∈ B then G.baseMass b else 0 := by
        simp [G.baseGrid_cellMass]
      _ = _ := by
        unfold GridFibers.unionMass
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b ∈ B
        · simp [hb, (hmem b).mp hb]
        · simp [hb, mt (hmem b).mpr hb]
  refine ⟨?_, fun j => measureReal_mono (subset_iUnion R j)
    ((measure_congr hU) ▸ G.baseGrid.volume_realize_ne_top B)⟩
  rw [← measure_congr hU, ← directionalVariation_congr_ae hE, hmass, G.vertical_variation_realize]
  exact GridFibers.unionMass_le_verticalPerimeter G.baseMass G.baseMass_nonneg (G.fiber A)

end CubeWulff
