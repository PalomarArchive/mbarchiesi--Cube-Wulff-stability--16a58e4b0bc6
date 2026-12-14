module

public import CubeWulff.GridGluing
public import CubeWulff.GridAnchorGeometry

@[expose] public section

namespace CubeWulff.RectangularGrid
open MeasureTheory

variable {m : ℕ} (G : RectangularGrid (m + 1))

/-- The weighted interface mismatch (17) of the stack. -/
noncomputable def interfaceMismatch (A : Finset G.Index) : ℝ :=
  GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
    ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j * G.sectionMass A j

/-- The mean of the squared asymmetries of the unit-volume section prisms. -/
noncomputable def prismAsymmetryMeanSq (A : Finset G.Index) : ℝ :=
  ∑ j ∈ G.positiveLayers A, G.layerWidth j * G.sectionMass A j * alpha (m + 1) (G.sectionPrism A j) ^ 2

/-- All three estimates of Lemma 4, including (26) and (27) for every positive maximal mass. -/
theorem section_gluing (A : Finset G.Index) (hvol : volume (G.realize A) = 1)
    (jstar : G.LayerIndex) (hM : 0 < G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar) :
    let M := G.sectionMass A jstar
    let H := G.prismAsymmetryMeanSq A
    let V := G.interfaceMismatch A
    let α := alpha (m + 1) (G.realize A)
    0 ≤ V ∧ α ≤ Real.sqrt H + 18 * V / M ∧ α ^ 2 ≤ H + 72 * V / M ∧
      (1 / 2 ≤ M → α ^ 2 ≤ H + 144 * V) := by
  have h := G.gluing_estimates_of_section_anchor A hvol jstar hM hmax
    (G.alpha_le_anchorPrism_add A hvol jstar hM hmax)
  dsimp only at h ⊢
  rw [← G.normalized_eta_identity A _ hvol] at h
  have hV : GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar +
      (G.sectionMass A jstar - ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
        G.sectionMass A j) = G.interfaceMismatch A := by unfold interfaceMismatch; ring
  rw [hV] at h
  refine ⟨h.1, h.2.1, h.2.2, fun hhalf => h.2.2.trans (add_le_add_right ?_ _)⟩
  apply (div_le_iff₀ hM).mpr
  nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hhalf)]

end CubeWulff.RectangularGrid
