module

public import CubeWulff.GridHorizontal
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Maximal sections and the exact deficit bookkeeping for a unit-volume
rectangular grid. -/

namespace CubeWulff
namespace RectangularGrid

open MeasureTheory

variable {n : ℕ} (G : RectangularGrid (n + 1))

theorem exists_positive_layer (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) :
    ∃ j : G.LayerIndex, 0 < G.sectionMass A j := by
  by_contra hh
  push Not at hh
  have hzero (j : G.LayerIndex) : G.sectionMass A j = 0 := by
    have hp := G.sectionMass_nonneg A j
    linarith [hh j]
  have hmass := G.normalized_layer_mass A hvol
  simp only [hzero, mul_zero, Finset.sum_const_zero] at hmass
  norm_num at hmass

/-- A genuine maximizer among the finitely many actual layer sections. -/
theorem exists_maximal_section (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) :
    ∃ jstar : G.LayerIndex,
      0 < G.sectionMass A jstar ∧
      ∀ j : G.LayerIndex, G.sectionMass A j ≤ G.sectionMass A jstar := by
  obtain ⟨jpos, hpos⟩ := G.exists_positive_layer A hvol
  obtain ⟨jstar, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (G.sectionMass A) ⟨jpos, Finset.mem_univ jpos⟩
  exact ⟨jstar, lt_of_lt_of_le hpos (hmax jpos (Finset.mem_univ _)),
    fun j => hmax j (Finset.mem_univ _)⟩

theorem vertical_excess_nonneg (A : Finset G.Index) (jstar : G.LayerIndex) :
    0 ≤ GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
      G.sectionMass A jstar := by
  rw [G.sectionMass_eq_fiberMass]
  have h := GridFibers.sectionMass_le_unionMass G.baseMass
    (fun b => G.baseMass_nonneg b) (G.fiber A) jstar.val
  have hv := GridFibers.unionMass_le_verticalPerimeter G.baseMass
    (fun b => G.baseMass_nonneg b) (G.fiber A)
  linarith

end RectangularGrid
end CubeWulff
