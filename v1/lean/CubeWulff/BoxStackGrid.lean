module

public import CubeWulff.BoxStackPerimeter
public import CubeWulff.AsymmetryAE

@[expose] public section

namespace CubeWulff

open MeasureTheory Set

/-- Each unit-volume section prism is weighted by the volume of its original layer.
Sections of zero mass contribute zero. -/
noncomputable def boxStackPrismAsymmetryMeanSq {m N : ℕ} (R : Fin N → Set (Space m))
    (a : Fin (N + 1) → ℝ) : ℝ :=
  ∑ j, (a j.succ - a j.castSucc) * (volume (R j)).toReal *
    alpha (m + 1) (prism m (R j) 0 (volume (R j)).toReal⁻¹) ^ 2

/-- The mean of the squared section-prism asymmetries is unchanged by a common
grid representation with the prescribed vertical cuts. -/
theorem RectangularGrid.prismAsymmetryMeanSq_eq_boxStack {m N : ℕ}
    (G : RectangularGrid (m + 1)) (A : Finset G.Index) (e : G.LayerIndex ≃o Fin N)
    (R : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ)
    (hR : ∀ j, IsFiniteBoxUnion (R j))
    (hcuts : ∀ j, G.cut (Fin.last m) j.castSucc = a (e j).castSucc ∧
      G.cut (Fin.last m) j.succ = a (e j).succ)
    (hbase : ∀ j, G.baseGrid.realize (G.layerOccupancy A j) =ᵐ[volume] R (e j)) :
    G.prismAsymmetryMeanSq A = boxStackPrismAsymmetryMeanSq R a := by
  have hp := G.sectionMass_eq_boxStack A e hbase
  have hw := G.layerWidth_eq_boxStack e hcuts
  have hα (j : G.LayerIndex) : alpha (m + 1) (G.sectionPrism A j) =
      alpha (m + 1) (prism m (R (e j)) 0 (volume (R (e j))).toReal⁻¹) := by
    rw [RectangularGrid.sectionPrism, hp]
    exact alpha_eq_of_ae_eq (prism_congr_ae
      (G.baseGrid.measurableSet_realize _).nullMeasurableSet
      (hR (e j)).measurableSet.nullMeasurableSet (hbase j) _ _)
  unfold RectangularGrid.prismAsymmetryMeanSq boxStackPrismAsymmetryMeanSq
  rw [G.sum_positiveLayers A _ (by intro j hj; simp [hj])]
  apply Fintype.sum_equiv e.toEquiv _ _
  intro j
  rw [hw j, hp j, hα j]
  rfl

/-- Lemma 4 for the given unit-volume stack, using any section of maximal base mass. -/
theorem boxStack_gluing_at_max {m N : ℕ} (R : Fin N → Set (Space m))
    (a : Fin (N + 1) → ℝ) (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j))
    (hvol : volume (boxStack R a) = 1) (jstar : Fin N)
    (hM : 0 < (volume (R jstar)).toReal)
    (hmax : ∀ j, (volume (R j)).toReal ≤ (volume (R jstar)).toReal) :
    let M := (volume (R jstar)).toReal
    let H := boxStackPrismAsymmetryMeanSq R a
    let V := boxStackInterfaceMismatch R a
    let α := alpha (m + 1) (boxStack R a)
    0 ≤ V ∧ α ≤ Real.sqrt H + 18 * V / M ∧ α ^ 2 ≤ H + 72 * V / M ∧
      (1 / 2 ≤ M → α ^ 2 ≤ H + 144 * V) := by
  obtain ⟨G, A, e, hcut, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  have hp := G.sectionMass_eq_boxStack A e hsec
  have hMj : 0 < G.sectionMass A (e.symm jstar) := by simpa only [hp, e.apply_symm_apply] using hM
  have hmaxj (j : G.LayerIndex) : G.sectionMass A j ≤ G.sectionMass A (e.symm jstar) := by
    simpa only [hp, e.apply_symm_apply] using hmax (e j)
  have h := G.section_gluing A ((measure_congr hE).trans hvol) (e.symm jstar) hMj hmaxj
  dsimp only at h ⊢
  simpa only [hp, e.apply_symm_apply, alpha_eq_of_ae_eq hE,
    G.prismAsymmetryMeanSq_eq_boxStack A e R a hR hcut hsec,
    G.interfaceMismatch_eq_boxStack A e hcut hsec hE] using h

/-- Lemma 4 with the largest section mass computed from the given stack. -/
theorem boxStack_gluing {m N : ℕ} (R : Fin N → Set (Space m))
    (a : Fin (N + 1) → ℝ) (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j))
    (hvol : volume (boxStack R a) = 1) :
    let M := ⨆ j, (volume (R j)).toReal
    let H := boxStackPrismAsymmetryMeanSq R a
    let V := boxStackInterfaceMismatch R a
    let α := alpha (m + 1) (boxStack R a)
    0 < M ∧ 0 ≤ V ∧ α ≤ Real.sqrt H + 18 * V / M ∧ α ^ 2 ≤ H + 72 * V / M ∧
      (1 / 2 ≤ M → α ^ 2 ≤ H + 144 * V) := by
  obtain ⟨G, A, e, _, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  obtain ⟨jstar, hj, hjmax⟩ := G.exists_maximal_section A ((measure_congr hE).trans hvol)
  have hp := G.sectionMass_eq_boxStack A e hsec
  have hpos : 0 < (volume (R (e jstar))).toReal := by rwa [hp] at hj
  have hmax (j : Fin N) : (volume (R j)).toReal ≤ (volume (R (e jstar))).toReal := by
    simpa only [hp, e.apply_symm_apply] using hjmax (e.symm j)
  have : Nonempty (Fin N) := ⟨e jstar⟩
  have hM : (⨆ j, (volume (R j)).toReal) = (volume (R (e jstar))).toReal :=
    ciSup_eq_of_forall_le_of_forall_lt_exists_gt hmax (fun _ h => ⟨e jstar, h⟩)
  dsimp only
  rw [hM]
  exact ⟨hpos, boxStack_gluing_at_max R a ha hR hvol (e jstar) hpos hmax⟩

end CubeWulff
