module

public import CubeWulff.BoxStackPerimeter
public import CubeWulff.BoxUnionGridPrism

@[expose] public section

/-! Perimeter and deficit decomposition for a prescribed finite stack of box unions. -/

namespace CubeWulff

open MeasureTheory Set

/-- Equation (12), with the actual perimeters of the horizontal sections and the
distributional variation in the vertical direction. -/
theorem boxStack_perimeter_eq_slices_add_vertical {m N : ℕ}
    (R : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ)
    (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j)) :
    perimeter (boxStack R a) =
      (∑ j, (a j.succ - a j.castSucc) * perimeter (R j)) +
        (directionalVariation (boxStack R a) (Fin.last m)).toReal / 2 := by
  obtain ⟨G, A, e, hcut, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  rw [← perimeter_congr_ae hE, G.perimeter_realize_eq_facePerimeter,
    G.facePerimeter_eq_slices_add_runs,
    ← directionalVariation_congr_ae hE, G.vertical_variation_realize]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ (fun j => by
    rw [G.layerWidth_eq_boxStack e hcut, ← G.baseGrid.perimeter_realize_eq_facePerimeter,
      perimeter_congr_ae (hsec j)]
    rfl)

open scoped symmDiff

private def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem cast_jump (a b : Bool) :
    ((if b = a then 0 else 1 : ℕ) : ℝ) = |bit a - bit b| := by
  cases a <;> cases b <;> norm_num [bit]

private theorem jumps_ofFn {N : ℕ} (f : Fin (N + 1) → Bool) (previous : Bool) :
    (GridFibers.jumps previous (List.ofFn f) : ℝ) =
      |bit previous - bit (f 0)| +
        (∑ i : Fin N, |bit (f i.castSucc) - bit (f i.succ)|) + bit (f (Fin.last N)) := by
  induction N generalizing previous with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, GridFibers.jumps, Nat.cast_add, cast_jump]
    simp only [GridFibers.jumps, Fin.sum_univ_zero, add_zero, Fin.last_zero]
    cases f 0 <;> simp [bit]
  | succ N ih =>
    rw [List.ofFn_succ, GridFibers.jumps, Nat.cast_add, cast_jump,
      ih (fun i => f i.succ) (f 0), Fin.sum_univ_succ]
    simp [Fin.castSucc_succ, add_assoc]

/-- Equation (13) for prescribed sections with at least one layer. The two
end faces contribute the first and last section areas, and each internal
interface contributes the symmetric difference of its adjacent sections. -/
theorem boxStack_vertical_variation_eq_section_symmDiff {m N : ℕ}
    (R : Fin (N + 1) → Set (Space m)) (a : Fin (N + 2) → ℝ)
    (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j)) :
    (directionalVariation (boxStack R a) (Fin.last m)).toReal / 2 =
      ((volume (R 0)).toReal + (volume (R (Fin.last N))).toReal +
        ∑ i : Fin N, (volume (R i.castSucc ∆ R i.succ)).toReal) / 2 := by
  obtain ⟨G, A, e, _, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  rw [← directionalVariation_congr_ae hE, G.vertical_variation_realize]
  let f (b : G.BaseIndex) (i : Fin (N + 1)) := decide (G.join b (e.symm i) ∈ A)
  have hf (b : G.BaseIndex) : G.fiber A b = List.ofFn (f b) := G.fiber_eq_ofFn_reindex A e b
  have hs (i : Fin (N + 1)) :
      G.baseGrid.realize (G.layerOccupancy A (e.symm i)) =ᵐ[volume] R i := by
    simpa using hsec (e.symm i)
  have hp (i : Fin (N + 1)) :
      (∑ b : G.BaseIndex, G.baseMass b * bit (f b i)) = (volume (R i)).toReal := by
    rw [← measure_congr (hs i), ← G.sectionMass_eq_baseVolume]
    simp [RectangularGrid.sectionMass, bit, f]
  have hdist (i j : Fin (N + 1)) :
      (∑ b : G.BaseIndex, G.baseMass b * |bit (f b i) - bit (f b j)|) =
        (volume (R i ∆ R j)).toReal := by
    rw [← measure_congr (Filter.EventuallyEqSet.symmDiff (hs i) (hs j)),
      G.section_symmetricDifference_eq_fiberDistance]
    unfold GridFibers.sectionDistance GridFibers.occupiedAt
    apply Finset.sum_congr rfl
    intro b _
    rw [G.fiber_getD A b (e.symm i), G.fiber_getD A b (e.symm j)]
    simp [bit, f]
  have hstart (b : G.BaseIndex) : |bit false - bit (f b 0)| = bit (f b 0) := by
    cases f b 0 <;> norm_num [bit]
  have hsum :
      2 * GridFibers.verticalPerimeter G.baseMass (G.fiber A) =
        (volume (R 0)).toReal + (∑ i : Fin N, (volume (R i.castSucc ∆ R i.succ)).toReal) +
          (volume (R (Fin.last N))).toReal := by
    rw [← GridFibers.faceSum_eq_twice_verticalPerimeter]
    simp_rw [hf, jumps_ofFn, hstart, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hp, hdist]
  linarith

/-- Equation (18) for a prescribed unit-volume stack. Each section prism is
weighted by the volume of the original layer, so sections of zero mass contribute zero. -/
theorem boxStack_deficit_decomposition {m N : ℕ}
    (R : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ)
    (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j)) (hvol : volume (boxStack R a) = 1) :
    deficit (boxStack R a) =
      (∑ j, (a j.succ - a j.castSucc) * (volume (R j)).toReal *
        deficit (prism m (R j) 0 (volume (R j)).toReal⁻¹)) + boxStackInterfaceMismatch R a := by
  obtain ⟨G, A, e, hcut, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  have hv := (measure_congr hE).trans hvol
  obtain ⟨jstar, _, _⟩ := G.exists_maximal_section A hv
  have hgrid := G.face_deficit_prism_decomposition A hv jstar
  have hV :
      (GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar) +
        (∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
          (G.sectionMass A jstar - G.sectionMass A j)) = G.interfaceMismatch A := by
    unfold RectangularGrid.interfaceMismatch
    linarith [G.normalized_eta_identity A (G.sectionMass A jstar) hv]
  rw [← G.perimeter_realize_eq_facePerimeter, perimeter_congr_ae hE, hV,
    G.interfaceMismatch_eq_boxStack A e hcut hsec hE] at hgrid
  rw [deficit, Nat.cast_succ, hgrid]
  congr 1
  rw [G.sum_positiveLayers A _ (by intro j hj; simp [hj])]
  apply Fintype.sum_equiv e.toEquiv _ _
  intro j
  have hp := G.sectionMass_eq_boxStack A e hsec j
  have hw := G.layerWidth_eq_boxStack e hcut j
  change _ = (a (e j).succ - a (e j).castSucc) * (volume (R (e j))).toReal *
    deficit (prism m (R (e j)) 0 (volume (R (e j))).toReal⁻¹)
  rw [← hp, ← hw]
  by_cases hpos : 0 < G.sectionMass A j
  · have hP := prism_congr_ae (G.baseGrid.measurableSet_realize _).nullMeasurableSet
      (hR (e j)).measurableSet.nullMeasurableSet (hsec j) 0 (G.sectionMass A j)⁻¹
    have hD := deficit_congr_ae hP
    rw [deficit, Nat.cast_succ, G.baseGrid.perimeter_prism_realize _ (inv_pos.mpr hpos),
      G.baseGrid.perimeter_realize_eq_facePerimeter, sub_zero,
      ← G.sectionMass_eq_baseVolume A j] at hD
    rw [← hD, div_eq_inv_mul]
  · have hz := le_antisymm (le_of_not_gt hpos) (G.sectionMass_nonneg A j)
    simp [hz]

end CubeWulff
