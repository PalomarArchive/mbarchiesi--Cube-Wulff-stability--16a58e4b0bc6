module

public import CubeWulff.BoxUnionGrid
public import CubeWulff.GridDistance
public import CubeWulff.GridPerimeterEquality

@[expose] public section

/-! A prism over an occupied grid can be represented by a grid with one vertical layer. -/

namespace CubeWulff

open MeasureTheory Set

open scoped symmDiff

/-- Prisms over bases equal almost everywhere are themselves equal almost everywhere. -/
theorem prism_congr_ae {m : ℕ} {R S : Set (Space m)}
    (hR : NullMeasurableSet R volume) (hS : NullMeasurableSet S volume)
    (hRS : R =ᵐ[volume] S) (a b : ℝ) : prism m R a b =ᵐ[volume] prism m S a b := by
  apply measure_symmDiff_eq_zero_iff.mp
  rw [volume_prism_symmDiff m R S a b hR hS, measure_symmDiff_eq_zero_iff.mpr hRS, mul_zero]

namespace RectangularGrid

private def axis {n : ℕ} (G : RectangularGrid n) (i : Fin n) : AxisCuts :=
  ⟨G.count i, G.cut i, G.increasing i⟩

private def ofAxes {n : ℕ} (axes : Fin n → AxisCuts) : RectangularGrid n :=
  ⟨fun i => (axes i).count, fun i => (axes i).cut, fun i => (axes i).increasing⟩

private theorem exists_prism_grid {n : ℕ} (G : RectangularGrid n)
    {a b : ℝ} (hab : a < b) :
    ∃ (H : RectangularGrid (n + 1)) (j : H.LayerIndex),
      H.baseGrid = G ∧ (∀ k : H.LayerIndex, k = j) ∧
      H.cut (Fin.last n) j.castSucc = a ∧ H.cut (Fin.last n) j.succ = b := by
  let c : Fin 2 → ℝ := ![a, b]
  have hc : StrictMono c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [c]
  let v : AxisCuts := ⟨1, c, hc⟩
  let H := ofAxes (Fin.snoc (α := fun _ : Fin (n + 1) => AxisCuts) (axis G) v)
  have hbase : H.baseGrid = G := by
    change ofAxes (fun i => Fin.snoc (α := fun _ : Fin (n + 1) => AxisCuts) (axis G) v i.castSucc) = G
    simp only [Fin.snoc_castSucc]
    cases G
    rfl
  have hlast : axis H (Fin.last n) = v := by
    change Fin.snoc (α := fun _ : Fin (n + 1) => AxisCuts) (axis G) v (Fin.last n) = v
    exact Fin.snoc_last _ _
  have hvertical {D : AxisCuts} (h : D = v) :
      ∃ j : Fin D.count, (∀ k : Fin D.count, k = j) ∧
        D.cut j.castSucc = a ∧ D.cut j.succ = b := by
    subst D
    exact ⟨0, fun k => Fin.eq_zero k, rfl, rfl⟩
  obtain ⟨j, hj, ha, hb⟩ := hvertical hlast
  exact ⟨H, j, hbase, hj, ha, hb⟩

private theorem fiber_single_layer {n : ℕ} (H : RectangularGrid (n + 1))
    (A : Finset H.Index) (j : H.LayerIndex) (hj : ∀ k : H.LayerIndex, k = j)
    (b : H.BaseIndex) : H.fiber A b = [decide (H.join b j ∈ A)] := by
  have hcount : H.count (Fin.last n) = 1 := by
    let : Unique H.LayerIndex := ⟨⟨j⟩, hj⟩
    exact (Fintype.card_fin _).symm.trans (Fintype.card_unique : Fintype.card H.LayerIndex = 1)
  obtain ⟨bit, hbit⟩ := List.length_eq_one_iff.mp ((H.fiber_length A b).trans hcount)
  have hval : (j : ℕ) = 0 := by have hj' := j.isLt; omega
  have h := H.fiber_getD A b j
  rw [hbit, hval] at h
  rw [hbit]
  simpa using congrArg (fun x : Bool => [x]) h

private theorem facePerimeter_single_layer {n : ℕ} (H : RectangularGrid (n + 1))
    (B : Finset H.baseGrid.Index) (j : H.LayerIndex) (hj : ∀ k : H.LayerIndex, k = j) :
    H.facePerimeter (H.maskLayers B {j}) =
      H.layerWidth j * H.baseGrid.facePerimeter B + (volume (H.baseGrid.realize B)).toReal := by
  classical
  let A := H.maskLayers B {j}
  rw [H.facePerimeter_eq_slices_add_runs, Finset.sum_eq_single j]
  · have hocc : H.layerOccupancy A j = B := by simp [A, H.layerOccupancy_maskLayers]
    rw [hocc]
    congr 1
    rw [H.baseGrid.volume_realize_real, GridFibers.verticalPerimeter]
    change (∑ c : H.BaseIndex, H.baseMass c * (GridFibers.runs (H.fiber A c) : ℝ)) = _
    simp_rw [fiber_single_layer H A j hj]
    have hpoint (b : H.BaseIndex) :
        H.baseMass b * (GridFibers.runs [decide (H.join b j ∈ A)] : ℝ) =
          if b ∈ B then H.baseGrid.cellMass b else 0 := by
      by_cases hb : b ∈ B <;>
        simp [A, H.mem_maskLayers_join, hb, GridFibers.runs, GridFibers.starts,
          H.baseGrid_cellMass]
    simp_rw [hpoint]
    simp
  · intro k _ hkj
    exact (hkj (hj k)).elim
  · simp

private theorem realize_mask_singleton {n : ℕ} (H : RectangularGrid (n + 1))
    (B : Finset H.baseGrid.Index) (j : H.LayerIndex) :
    H.realize (H.maskLayers B {j}) =
      prism n (H.baseGrid.realize B) (H.cut (Fin.last n) j.castSucc)
        (H.cut (Fin.last n) j.succ) := by
  classical
  ext x
  have hcell (c : H.BaseIndex) : x ∈ H.cell (H.join c j) ↔
      x (Fin.last n) ∈ Ioo (H.cut (Fin.last n) j.castSucc) (H.cut (Fin.last n) j.succ) ∧
        (fun i => x i.castSucc) ∈ H.baseGrid.cell c := by
    simp only [cell, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_iff_castSucc,
      baseGrid, lower, upper, join, Fin.snoc_castSucc, Fin.snoc_last]
  rw [H.mem_realize]
  change _ ↔ _ ∧ (fun i => x i.castSucc) ∈ H.baseGrid.realize B
  rw [H.baseGrid.mem_realize]
  constructor
  · rintro ⟨q, hq, hxq⟩
    obtain ⟨⟨k, c⟩, rfl⟩ := H.indexEquiv.surjective q
    rw [H.indexEquiv_apply] at hq hxq
    obtain ⟨hc, hk⟩ := (H.mem_maskLayers_join B {j} c k).mp hq
    obtain rfl := Finset.mem_singleton.mp hk
    obtain ⟨ht, hxc⟩ := (hcell c).mp hxq
    exact ⟨ht, c, hc, hxc⟩
  · rintro ⟨ht, c, hc, hxc⟩
    exact ⟨H.join c j, (H.mem_maskLayers_join B {j} c j).mpr ⟨hc, by simp⟩,
      (hcell c).mpr ⟨ht, hxc⟩⟩

/-- Realize a prism by a single added layer, and compute its exposed-face perimeter. -/
theorem exists_prism_realization {n : ℕ} (G : RectangularGrid n) (B : Finset G.Index)
    {a b : ℝ} (hab : a < b) :
    ∃ (H : RectangularGrid (n + 1)) (A : Finset H.Index),
      H.realize A =ᵐ[volume] prism n (G.realize B) a b ∧
      H.facePerimeter A = (b - a) * G.facePerimeter B + (volume (G.realize B)).toReal := by
  obtain ⟨H, j, hbase, huniq, ha, hb⟩ := exists_prism_grid G hab
  subst G
  refine ⟨H, H.maskLayers B {j}, ?_, ?_⟩
  · rw [realize_mask_singleton, ha, hb]
  · simpa [layerWidth, ha, hb] using facePerimeter_single_layer H B j huniq

/-- The distributional perimeter of a prism over a finite occupied grid. -/
theorem perimeter_prism_realize {n : ℕ} (G : RectangularGrid n) (B : Finset G.Index)
    {a b : ℝ} (hab : a < b) :
    perimeter (prism n (G.realize B) a b) =
      (b - a) * perimeter (G.realize B) + (volume (G.realize B)).toReal := by
  obtain ⟨H, A, hA, hface⟩ := G.exists_prism_realization B hab
  rw [← perimeter_congr_ae hA, H.perimeter_realize_eq_facePerimeter,
    G.perimeter_realize_eq_facePerimeter, hface]

end RectangularGrid

/-- The lateral perimeter of an interval prism is its height times the perimeter of its
base, and its two end faces contribute the volume of the base. -/
theorem IsFiniteBoxUnion.perimeter_prism {n : ℕ} {R : Set (Space n)}
    (hR : IsFiniteBoxUnion R) {a b : ℝ} (hab : a < b) :
    perimeter (CubeWulff.prism n R a b) = (b - a) * perimeter R + (volume R).toReal := by
  obtain ⟨G, B, hB⟩ := hR.exists_grid_realization
  have hP := prism_congr_ae (G.measurableSet_realize B).nullMeasurableSet
    hR.measurableSet.nullMeasurableSet hB a b
  rw [← perimeter_congr_ae hP, G.perimeter_prism_realize B hab,
    perimeter_congr_ae hB, measure_congr hB]

end CubeWulff
