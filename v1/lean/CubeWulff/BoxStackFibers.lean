module

public import CubeWulff.BoxStackPerimeter

@[expose] public section

namespace CubeWulff

open MeasureTheory Set

/-- The number of maximal consecutive runs of sections containing a point in the base. -/
noncomputable def boxStackFiberRuns {m N : ℕ} (R : Fin N → Set (Space m)) (x : Space m) : ℕ := by
  classical
  exact GridFibers.runs (List.ofFn fun j => decide (x ∈ R j))

/-- Equation (14) writes the vertical perimeter as the integral of the number of runs of occupied layers. -/
theorem boxStack_vertical_perimeter_eq_integral_runs {m N : ℕ}
    (R : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ)
    (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j)) :
    (directionalVariation (boxStack R a) (Fin.last m)).toReal / 2 =
      ∫ x, (boxStackFiberRuns R x : ℝ) := by
  classical
  obtain ⟨G, A, e, _, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  let f (b : G.BaseIndex) : Space m → ℝ :=
    (G.baseGrid.cell b).indicator (fun _ => (GridFibers.runs (G.fiber A b) : ℝ))
  have hfiber := G.fiber_eq_ofFn_reindex A e
  have hrun : (fun x => (boxStackFiberRuns R x : ℝ)) =ᵐ[volume] (fun x => ∑ b, f b x) := by
    have hsections : ∀ᵐ x ∂(volume : Measure (Space m)), ∀ j : G.LayerIndex,
        (x ∈ G.baseGrid.realize (G.layerOccupancy A j)) = (x ∈ R (e j)) :=
      ae_all_iff.mpr hsec
    filter_upwards [hsections] with x hx
    have hxsec (j : Fin N) :
        x ∈ G.baseGrid.realize (G.layerOccupancy A (e.symm j)) ↔ x ∈ R j := by
      simpa only [e.apply_symm_apply] using Iff.of_eq (hx (e.symm j))
    by_cases hcell : ∃ b : G.BaseIndex, x ∈ G.baseGrid.cell b
    · obtain ⟨b, hb⟩ := hcell
      have hmem (j : Fin N) :
          x ∈ G.baseGrid.realize (G.layerOccupancy A (e.symm j)) ↔ G.join b (e.symm j) ∈ A := by
        rw [G.baseGrid.mem_realize, ← G.mem_layerOccupancy]
        constructor
        · rintro ⟨c, hc, hxc⟩
          rwa [G.baseGrid.index_unique hxc hb] at hc
        · intro h
          exact ⟨b, h, hb⟩
      have hbits : (List.ofFn fun j : Fin N => decide (x ∈ R j)) = G.fiber A b := by
        rw [hfiber b]
        congr 1
        funext j
        exact decide_eq_decide.mpr ((hxsec j).symm.trans (hmem j))
      rw [Finset.sum_eq_single b, boxStackFiberRuns, hbits]
      · exact (Set.indicator_of_mem hb (fun _ => (GridFibers.runs (G.fiber A b) : ℝ))).symm
      · intro c _ hcb
        exact Set.indicator_of_notMem (fun hc => hcb (G.baseGrid.index_unique hc hb)) _
      · simp
    · have hnone (j : Fin N) : x ∉ R j := by
        intro hj
        obtain ⟨b, _, hb⟩ := G.baseGrid.mem_realize.mp ((hxsec j).mpr hj)
        exact hcell ⟨b, hb⟩
      have hzero : boxStackFiberRuns R x = 0 := by
        unfold boxStackFiberRuns GridFibers.runs
        apply (GridFibers.starts_false_eq_zero_iff _).mpr
        simp [hnone, List.ofFn_const]
      have hall (b : G.BaseIndex) : f b x = 0 :=
        Set.indicator_of_notMem (fun hb => hcell ⟨b, hb⟩) _
      simp [hzero, hall]
  have hfin (b : G.BaseIndex) : volume (G.baseGrid.cell b) ≠ ⊤ := by
    rw [G.baseGrid.volume_cell]
    exact ENNReal.ofReal_ne_top
  have hfi (b : G.BaseIndex) : Integrable (f b) volume :=
    (integrableOn_const (C := (GridFibers.runs (G.fiber A b) : ℝ)) (hfin b)).integrable_indicator
      (G.baseGrid.measurableSet_cell b)
  rw [← directionalVariation_congr_ae hE, G.vertical_variation_realize, integral_congr_ae hrun,
    integral_finsetSum _ (fun b _ => hfi b), GridFibers.verticalPerimeter]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [f]
  rw [integral_indicator_const _ (G.baseGrid.measurableSet_cell b), smul_eq_mul,
    Measure.real, G.baseGrid.volume_cell_real, G.baseGrid_cellMass]

end CubeWulff
