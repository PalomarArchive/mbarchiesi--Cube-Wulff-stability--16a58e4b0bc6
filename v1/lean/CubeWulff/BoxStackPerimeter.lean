module

public import CubeWulff.BoxStackGridGeometry
public import CubeWulff.StackPerimeter
public import CubeWulff.GridWulff

@[expose] public section

namespace CubeWulff
open MeasureTheory Set

/-- The mismatch (17) of a prescribed stack, with its distributional vertical variation. -/
noncomputable def boxStackInterfaceMismatch {m N : ℕ} (R : Fin N → Set (Space m))
    (a : Fin (N + 1) → ℝ) : ℝ :=
  (directionalVariation (boxStack R a) (Fin.last m)).toReal / 2 -
    ∑ i, (a i.succ - a i.castSucc) * (volume (R i)).toReal * (volume (R i)).toReal

namespace RectangularGrid
variable {m N : ℕ} (G : RectangularGrid (m + 1)) {R : Fin N → Set (Space m)}
    {a : Fin (N + 1) → ℝ}

theorem layerWidth_eq_boxStack (e : G.LayerIndex ≃o Fin N)
    (hcut : ∀ j, G.cut (Fin.last m) j.castSucc = a (e j).castSucc ∧
      G.cut (Fin.last m) j.succ = a (e j).succ) (j : G.LayerIndex) :
    G.layerWidth j = a (e j).succ - a (e j).castSucc := by
  simp [layerWidth, (hcut j).1, (hcut j).2]

theorem sectionMass_eq_boxStack (A : Finset G.Index) (e : G.LayerIndex ≃o Fin N)
    (hsec : ∀ j, G.baseGrid.realize (G.layerOccupancy A j) =ᵐ[volume] R (e j)) (j : G.LayerIndex) :
    G.sectionMass A j = (volume (R (e j))).toReal :=
  (G.sectionMass_eq_baseVolume A j).trans (congrArg ENNReal.toReal (measure_congr (hsec j)))

theorem interfaceMismatch_eq_boxStack (A : Finset G.Index) (e : G.LayerIndex ≃o Fin N)
    (hcut : ∀ j, G.cut (Fin.last m) j.castSucc = a (e j).castSucc ∧
      G.cut (Fin.last m) j.succ = a (e j).succ)
    (hsec : ∀ j, G.baseGrid.realize (G.layerOccupancy A j) =ᵐ[volume] R (e j))
    (hE : G.realize A =ᵐ[volume] boxStack R a) :
    G.interfaceMismatch A = boxStackInterfaceMismatch R a := by
  unfold interfaceMismatch boxStackInterfaceMismatch
  rw [← G.vertical_variation_realize, directionalVariation_congr_ae hE]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ (fun j => by
    rw [G.layerWidth_eq_boxStack e hcut, G.sectionMass_eq_boxStack A e hsec]
    rfl)

end RectangularGrid

/-- The second conclusion of Lemma 3 for the sections prescribed by the given presentation. -/
theorem boxStack_deficit_ge_maximal_section {m N : ℕ} (hm : 1 ≤ m)
    (R : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ)
    (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j)) (hvol : volume (boxStack R a) = 1)
    (jstar : Fin N) (hmax : ∀ j, (volume (R j)).toReal ≤ (volume (R jstar)).toReal) :
    g m (volume (R jstar)).toReal ≤ deficit (boxStack R a) := by
  obtain ⟨G, A, e, _, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  have hv := (measure_congr hE).trans hvol
  have hp := G.sectionMass_eq_boxStack A e hsec
  obtain ⟨j, hj, _⟩ := G.exists_maximal_section A hv
  have hstar : 0 < G.sectionMass A (e.symm jstar) := by
    rw [hp, e.apply_symm_apply]
    exact (hj.trans_eq (hp j)).trans_le (hmax (e j))
  have h := RectangularGrid.face_deficit_ge_g_of_maximal_section hm G A hv (e.symm jstar) hstar (fun j => by
    rw [hp, hp, e.apply_symm_apply]; exact hmax (e j))
  rw [hp, e.apply_symm_apply, ← G.perimeter_realize_eq_facePerimeter, perimeter_congr_ae hE] at h
  simpa only [deficit, Nat.cast_add, Nat.cast_one] using h

/-- Formula (19) for arbitrary prescribed box-union sections, with cumulative layer volumes. -/
theorem boxStack_directed_variation_identity {m N : ℕ} (R : Fin (N + 1) → Set (Space m))
    (a : Fin (N + 2) → ℝ) (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j))
    (hvol : volume (boxStack R a) = 1) :
    let μ := fun j : Fin (N + 1) => (a j.succ - a j.castSucc) * (volume (R j)).toReal
    let s := Fin.partialSum μ
    boxStackInterfaceMismatch R a =
      ∑ i : Fin N, (s i.succ.castSucc * (volume (R i.succ \ R i.castSucc)).toReal +
        (1 - s i.succ.castSucc) * (volume (R i.castSucc \ R i.succ)).toReal) := by
  let μ (j : Fin (N + 1)) := (a j.succ - a j.castSucc) * (volume (R j)).toReal
  obtain ⟨G, A, e, hc, hsec, hE⟩ := exists_boxStack_grid_realization R a ha hR
  have hμ (j : Fin (N + 1)) :
      G.layerWidth (e.symm j) * G.sectionMass A (e.symm j) = μ j := by
    rw [G.layerWidth_eq_boxStack e hc, G.sectionMass_eq_boxStack A e hsec, e.apply_symm_apply]
  have hmass : ∑ j, μ j = 1 := by
    rw [← G.normalized_layer_mass A ((measure_congr hE).trans hvol)]
    exact Fintype.sum_equiv e.symm.toEquiv _ _ fun j => (hμ j).symm
  have hone : Fin.partialSum μ (Fin.last _) = 1 := by
    change ((List.ofFn μ).take (N + 1)).sum = 1
    rw [List.take_of_length_le (by simp), List.sum_ofFn, hmass]
  have h := G.directed_variation_identity A e (Fin.partialSum μ) (Fin.partialSum_zero _) hone
    (fun i => by rw [hμ]; simp [Fin.partialSum_succ])
  dsimp only at h ⊢
  rw [← G.interfaceMismatch_eq_boxStack A e hc hsec hE]
  unfold RectangularGrid.interfaceMismatch
  rw [← e.symm.toEquiv.sum_comp (fun j => G.layerWidth j * G.sectionMass A j * G.sectionMass A j)]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  have hs (j : Fin (N + 1)) : G.baseGrid.realize (G.layerOccupancy A (e.symm j)) =ᵐ[volume] R j := by
    simpa using hsec (e.symm j)
  rw [measure_congr (ae_eq_set_sdiff (hs i.succ) (hs i.castSucc)),
    measure_congr (ae_eq_set_sdiff (hs i.castSucc) (hs i.succ))]

end CubeWulff
