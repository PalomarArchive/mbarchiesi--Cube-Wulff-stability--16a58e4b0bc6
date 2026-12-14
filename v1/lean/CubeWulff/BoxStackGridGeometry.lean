module

public import CubeWulff.BoxUnionGridPrism

@[expose] public section

/-! A common rectangular grid for a prescribed finite stack of box unions. -/

namespace CubeWulff

open MeasureTheory Set

/-- A stack with the given horizontal sections and consecutive open vertical intervals. -/
def boxStack {m N : ℕ} (R : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ) :
    Set (Space (m + 1)) :=
  ⋃ j, prism m (R j) (a j.castSucc) (a j.succ)

private theorem exists_common_box_grid {m N : ℕ} (R : Fin N → Set (Space m))
    (hR : ∀ j, IsFiniteBoxUnion (R j)) :
    ∃ (G : RectangularGrid m) (B : Fin N → Finset G.Index), ∀ j, G.realize (B j) =ᵐ[volume] R j := by
  classical
  choose K l u hu using hR
  let e := Fintype.equivFin (Σ j : Fin N, Fin (K j))
  obtain ⟨G, hG⟩ := RectangularGrid.exists_openBox_grid
    (fun k => l (e.symm k).1 (e.symm k).2) (fun k => u (e.symm k).1 (e.symm k).2)
  let D (j : Fin N) (k : Fin (K j)) := G.boxCells (l j k) (u j k)
  let B (j : Fin N) := Finset.univ.biUnion (D j)
  have hbox (j : Fin N) (k : Fin (K j)) :
      G.realize (D j k) =ᵐ[volume] openBox (l j k) (u j k) := by
    let d : Σ j : Fin N, Fin (K j) := ⟨j, k⟩
    have h := hG (e d)
    rw [e.symm_apply_apply d] at h
    exact h
  refine ⟨G, B, fun j => ?_⟩
  have hfull : G.realize (B j) = ⋃ k : Fin (K j), G.realize (D j k) := by
    ext x
    simp only [G.mem_realize, B, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_iUnion]
    grind
  rw [hfull, hu j]
  exact Filter.EventuallyEqSet.countable_iUnion (hbox j)

namespace RectangularGrid

private theorem exists_grid_with_last_cuts {m N : ℕ} (H : RectangularGrid m)
    (a : Fin (N + 1) → ℝ) (ha : StrictMono a) :
    ∃ (G : RectangularGrid (m + 1)) (e : G.LayerIndex ≃o Fin N),
      G.baseGrid = H ∧ ∀ j : G.LayerIndex,
        G.cut (Fin.last m) j.castSucc = a (e j).castSucc ∧
        G.cut (Fin.last m) j.succ = a (e j).succ := by
  let C (i : Fin m) : AxisCuts := ⟨H.count i, H.cut i, H.increasing i⟩
  let lastAxis : AxisCuts := ⟨N, a, ha⟩
  let axes : Fin (m + 1) → AxisCuts := Fin.snoc C lastAxis
  let G : RectangularGrid (m + 1) := ⟨fun i => (axes i).count, fun i => (axes i).cut,
    fun i => (axes i).increasing⟩
  have hbase : G.baseGrid = H := by
    let ofAxes (c : Fin m → AxisCuts) : RectangularGrid m :=
      ⟨fun i => (c i).count, fun i => (c i).cut, fun i => (c i).increasing⟩
    change ofAxes (fun i => axes i.castSucc) = H
    rw [show (fun i => axes i.castSucc) = C from funext (fun i => Fin.snoc_castSucc ..)]
  have hlast : axes (Fin.last m) = lastAxis := Fin.snoc_last ..
  have hcuts {D : AxisCuts} (he : D = lastAxis) : ∃ e : Fin D.count ≃o Fin N, ∀ j,
      D.cut j.castSucc = a (e j).castSucc ∧ D.cut j.succ = a (e j).succ := by
    subst D
    exact ⟨OrderIso.refl _, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨e, he⟩ := hcuts hlast
  exact ⟨G, e, hbase, he⟩

/-- The realization of the occupied cells is the union of its actual open section prisms. -/
theorem realize_eq_iUnion_layerPrism {m : ℕ} (G : RectangularGrid (m + 1))
    (A : Finset G.Index) :
    G.realize A = ⋃ j : G.LayerIndex, prism m (G.baseGrid.realize (G.layerOccupancy A j))
      (G.cut (Fin.last m) j.castSucc) (G.cut (Fin.last m) j.succ) := by
  have hcell (b : G.BaseIndex) (j : G.LayerIndex) :
      G.cell (G.join b j) = prism m (G.baseGrid.cell b)
        (G.cut (Fin.last m) j.castSucc) (G.cut (Fin.last m) j.succ) := by
    ext x
    simp only [cell, mem_pi, mem_univ, true_implies, Fin.forall_iff_castSucc,
      prism, mem_ofPred_eq, lower, upper, join, Fin.snoc_castSucc, Fin.snoc_last]
  ext x
  simp only [mem_iUnion, G.mem_realize]
  constructor
  · rintro ⟨c, hA, hxc⟩
    obtain ⟨⟨j, b⟩, rfl⟩ := G.indexEquiv.surjective c
    rw [G.indexEquiv_apply] at hA hxc
    rw [hcell] at hxc
    exact ⟨j, hxc.1, G.baseGrid.mem_realize.mpr ⟨b, (G.mem_layerOccupancy A j b).mpr hA, hxc.2⟩⟩
  · rintro ⟨j, hx⟩
    obtain ⟨b, hb, hxb⟩ := G.baseGrid.mem_realize.mp hx.2
    exact ⟨G.join b j, (G.mem_layerOccupancy A j b).mp hb, (hcell b j).symm ▸ ⟨hx.1, hxb⟩⟩

end RectangularGrid

/-- A prescribed finite stack has a common grid representation up to null sets, with
its exact vertical cuts and with the given sections represented layer by layer. -/
theorem exists_boxStack_grid_realization {m N : ℕ} (R : Fin N → Set (Space m))
    (a : Fin (N + 1) → ℝ) (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j)) :
    ∃ (G : RectangularGrid (m + 1)) (A : Finset G.Index) (e : G.LayerIndex ≃o Fin N),
      (∀ j, G.cut (Fin.last m) j.castSucc = a (e j).castSucc ∧
        G.cut (Fin.last m) j.succ = a (e j).succ) ∧
      (∀ j, G.baseGrid.realize (G.layerOccupancy A j) =ᵐ[volume] R (e j)) ∧
      G.realize A =ᵐ[volume] boxStack R a := by
  classical
  obtain ⟨H, B, hB⟩ := exists_common_box_grid R hR
  obtain ⟨G, e, hbase, hcuts⟩ := H.exists_grid_with_last_cuts a ha
  subst H
  let A := Finset.univ.filter (fun c : G.Index => (G.indexEquiv.symm c).2 ∈ B (e (G.indexEquiv.symm c).1))
  have hsection (j : G.LayerIndex) : G.layerOccupancy A j = B (e j) := by
    ext b
    rw [G.mem_layerOccupancy, ← G.indexEquiv_apply j b]
    simp [A]
  refine ⟨G, A, e, hcuts, fun j => hsection j ▸ hB (e j), ?_⟩
  rw [G.realize_eq_iUnion_layerPrism]
  have hprism (j : G.LayerIndex) :
      prism m (G.baseGrid.realize (G.layerOccupancy A j))
          (G.cut (Fin.last m) j.castSucc) (G.cut (Fin.last m) j.succ) =ᵐ[volume]
        prism m (R (e j)) (a (e j).castSucc) (a (e j).succ) := by
    rw [hsection, (hcuts j).1, (hcuts j).2]
    exact prism_congr_ae (G.baseGrid.measurableSet_realize _).nullMeasurableSet
      (hR (e j)).measurableSet.nullMeasurableSet (hB (e j)) _ _
  have he := e.toEquiv.surjective.iUnion_comp
    (fun j => prism m (R j) (a j.castSucc) (a j.succ))
  exact (Filter.EventuallyEqSet.countable_iUnion hprism).trans he.eventuallyEq

/-- Every finite box union has an almost-everywhere stack presentation with strictly
increasing vertical cuts and finite box unions as its sections. -/
theorem IsFiniteBoxUnion.exists_boxStack {m : ℕ} {E : Set (Space (m + 1))}
    (hE : IsFiniteBoxUnion E) :
    ∃ (N : ℕ) (R : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ),
      StrictMono a ∧ (∀ j, IsFiniteBoxUnion (R j)) ∧ E =ᵐ[volume] boxStack R a := by
  obtain ⟨G, A, hA⟩ := hE.exists_grid_realization
  refine ⟨G.count (Fin.last m), fun j => G.baseGrid.realize (G.layerOccupancy A j),
    G.cut (Fin.last m), G.increasing (Fin.last m), fun j => ?_, ?_⟩
  · exact G.baseGrid.isFiniteBoxUnion_realize (G.layerOccupancy A j)
  · exact hA.symm.trans (G.realize_eq_iUnion_layerPrism A).eventuallyEq

end CubeWulff
