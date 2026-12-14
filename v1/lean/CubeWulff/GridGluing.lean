module

public import CubeWulff.GridStack

@[expose] public section

/-! Assembly of the actual section-prism estimates for a unit-volume grid.
The only geometric input here is the small-surplus anchor construction. -/

namespace CubeWulff.RectangularGrid
open MeasureTheory

variable {n : ℕ} (G : RectangularGrid (n + 1))

theorem gluing_estimates_of_section_anchor
    (A : Finset G.Index) (hvol : volume (G.realize A) = 1)
    (jstar : G.LayerIndex) (hMpos : 0 < G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar)
    (hanchor : GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
        G.sectionMass A jstar ≤ G.sectionMass A jstar / 8 →
      alpha (n + 1) (G.realize A) ≤ alpha (n + 1) (G.sectionPrism A jstar) +
        16 * ((GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar) +
          ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
            (G.sectionMass A jstar - G.sectionMass A j)) / G.sectionMass A jstar) :
    let V := GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar +
      ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j * (G.sectionMass A jstar - G.sectionMass A j)
    let H := ∑ j ∈ G.positiveLayers A, G.layerWidth j * G.sectionMass A j *
        alpha (n + 1) (G.sectionPrism A j) ^ 2
    0 ≤ V ∧ alpha (n + 1) (G.realize A) ≤ Real.sqrt H + 18 * V / G.sectionMass A jstar ∧
      alpha (n + 1) (G.realize A) ^ 2 ≤ H + 72 * V / G.sectionMass A jstar := by
  let M := G.sectionMass A jstar
  let σ := GridFibers.verticalPerimeter G.baseMass (G.fiber A) - M
  let η := ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j * (M - G.sectionMass A j)
  let V := σ + η
  let μ := fun j => G.layerWidth j * G.sectionMass A j
  let a := fun j => alpha (n + 1) (G.sectionPrism A j)
  have hσ : 0 ≤ σ := G.vertical_excess_nonneg A jstar
  have hη : 0 ≤ η := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (G.layerWidth_pos j).le (G.sectionMass_nonneg A j))
      (sub_nonneg.mpr (hmax j))
  have hV : 0 ≤ V := add_nonneg hσ hη
  have hμ : ∀ j ∈ G.positiveLayers A, 0 ≤ μ j := by
    intro j _
    exact mul_nonneg (G.layerWidth_pos j).le (G.sectionMass_nonneg A j)
  have hnear : alpha (n + 1) (G.realize A) ≤ a jstar + 16 * V / M := by
    by_cases hs : σ ≤ M / 8
    · exact hanchor hs
    · have hv : 2 ≤ 16 * V / M := by
        apply (le_div_iff₀ hMpos).mpr
        change 2 * M ≤ 16 * (σ + η)
        have hx : M / 8 ≤ σ + η :=
          (le_of_lt (lt_of_not_ge hs)).trans (le_add_of_nonneg_right hη)
        calc
          2 * M = 16 * (M / 8) := by ring
          _ ≤ 16 * (σ + η) := mul_le_mul_of_nonneg_left hx (by norm_num)
      have ha := alpha_nonneg (n + 1) (G.sectionPrism A jstar)
      have htwo := alpha_le_two (n + 1) hvol
      dsimp [a]
      linarith
  have hcompare : a jstar ≤ (∑ j ∈ G.positiveLayers A, μ j * a j) + 2 * V / M := by
    have h := G.alpha_anchorPrism_le_average A jstar hvol hMpos hmax
    change a jstar ≤ (∑ j ∈ G.positiveLayers A, μ j * a j) + 2 * (η + σ) / M at h
    simpa only [V, add_comm η σ] using h
  have hg := gluing_from_anchor_of_pos (G.positiveLayers A) μ a hμ
    (G.normalized_positive_layer_mass A hvol)
    (fun j _ => alpha_nonneg (n + 1) (G.sectionPrism A j))
    (fun j hj => alpha_le_two (n + 1)
      (G.volume_sectionPrism A j ((G.mem_positiveLayers A j).mp hj)))
    (alpha_nonneg (n + 1) (G.realize A)) (alpha_le_two (n + 1) hvol)
    hV hMpos hnear hcompare
  exact ⟨hV, hg⟩

theorem gluing_of_section_anchor
    (A : Finset G.Index) (hvol : volume (G.realize A) = 1)
    (jstar : G.LayerIndex) (hM : (1 : ℝ) / 2 ≤ G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar)
    (hanchor : GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
        G.sectionMass A jstar ≤ G.sectionMass A jstar / 8 →
      alpha (n + 1) (G.realize A) ≤ alpha (n + 1) (G.sectionPrism A jstar) +
        16 * ((GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar) +
          ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
            (G.sectionMass A jstar - G.sectionMass A j)) / G.sectionMass A jstar) :
    let V := GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar +
      ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j * (G.sectionMass A jstar - G.sectionMass A j)
    0 ≤ V ∧ alpha (n + 1) (G.realize A) ^ 2 ≤
      (∑ j ∈ G.positiveLayers A, G.layerWidth j * G.sectionMass A j *
        alpha (n + 1) (G.sectionPrism A j) ^ 2) + 144 * V := by
  have hMpos : 0 < G.sectionMass A jstar := by linarith
  obtain ⟨hV, _, hsquare⟩ := G.gluing_estimates_of_section_anchor A hvol jstar hMpos hmax hanchor
  refine ⟨hV, hsquare.trans (add_le_add_right ?_ _)⟩
  apply (div_le_iff₀ hMpos).mpr
  nlinarith [mul_nonneg hV (sub_nonneg.mpr hM)]

theorem stability_of_sectionPrisms_and_anchor (hn : 1 ≤ n)
    (A : Finset G.Index) (hvol : volume (G.realize A) = 1)
    (jstar : G.LayerIndex) (hM : (1 : ℝ) / 2 ≤ G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar)
    (hprism : ∀ j ∈ G.positiveLayers A,
      alpha (n + 1) (G.sectionPrism A j) ^ 2 ≤
        (72 * ((n : ℝ) + 1)) *
          ((G.baseGrid).facePerimeter (G.layerOccupancy A j) / G.sectionMass A j +
            G.sectionMass A j - ((n : ℝ) + 1)))
    (hanchor : GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
        G.sectionMass A jstar ≤ G.sectionMass A jstar / 8 →
      alpha (n + 1) (G.realize A) ≤ alpha (n + 1) (G.sectionPrism A jstar) +
        16 * ((GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar) +
          ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
            (G.sectionMass A jstar - G.sectionMass A j)) / G.sectionMass A jstar) :
    alpha (n + 1) (G.realize A) ^ 2 ≤
      (72 * ((n : ℝ) + 1)) * (G.facePerimeter A - ((n : ℝ) + 1)) := by
  let μ := fun j => G.layerWidth j * G.sectionMass A j
  let a := fun j => alpha (n + 1) (G.sectionPrism A j)
  let d := fun j => (G.baseGrid).facePerimeter (G.layerOccupancy A j) / G.sectionMass A j +
    G.sectionMass A j - ((n : ℝ) + 1)
  have hμ : ∀ j ∈ G.positiveLayers A, 0 ≤ μ j := by
    intro j _
    exact mul_nonneg (G.layerWidth_pos j).le (G.sectionMass_nonneg A j)
  obtain ⟨hV, hg⟩ := G.gluing_of_section_anchor A hvol jstar hM hmax hanchor
  have hK : 144 ≤ 72 * ((n : ℝ) + 1) := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact stack_transfer (G.positiveLayers A) μ a d hμ hV hK hprism hg
    (G.face_deficit_prism_decomposition A hvol jstar)

end CubeWulff.RectangularGrid
