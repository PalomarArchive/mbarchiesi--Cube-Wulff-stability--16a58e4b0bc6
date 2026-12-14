module

public import CubeWulff.GridGluing
public import CubeWulff.GridAnchorGeometry
public import CubeWulff.GridPrismStability
public import CubeWulff.GridOneDimensional
public import CubeWulff.GridNormalization

@[expose] public section

/-! The stability inequality with coefficient 1/(72 n) for every occupied
finite rectangular grid. This theorem concerns the actual symmetric-difference
asymmetry and exposed-face perimeter. -/

namespace CubeWulff
open MeasureTheory

/-- The complete dimension induction for unit-volume finite grids. -/
theorem unit_grid_stability : UnitGridStability := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn G A hvol
    cases n with
    | zero => omega
    | succ m =>
      have hm : 1 ≤ m := by omega
      obtain ⟨jstar, hM, hmax⟩ := G.exists_maximal_section A hvol
      by_cases hsmall : G.sectionMass A jstar ≤ (1 : ℝ) / 2
      · simpa only [Nat.cast_add, Nat.cast_one] using
          G.stability_of_small_maximal_section hm A hvol jstar hM hmax hsmall
      · have hlarge : (1 : ℝ) / 2 ≤ G.sectionMass A jstar := le_of_lt (lt_of_not_ge hsmall)
        have htarget := G.stability_of_sectionPrisms_and_anchor hm A hvol jstar hlarge hmax
        have hp : ∀ j ∈ G.positiveLayers A,
            alpha (m + 1) (G.sectionPrism A j) ^ 2 ≤
              (72 * ((m : ℝ) + 1)) *
                ((G.baseGrid).facePerimeter (G.layerOccupancy A j) / G.sectionMass A j +
                  G.sectionMass A j - ((m : ℝ) + 1)) := by
          intro j hj
          have hpj := (G.mem_positiveLayers A j).mp hj
          by_cases hm1 : m = 1
          · subst m
            have hb := (G.baseGrid).grid_prism_stability_dim_one (G.layerOccupancy A j)
              (fun H B hv => H.alpha_sq_le_four_face_deficit_one B hv)
              hpj (G.sectionMass_eq_baseVolume A j).symm
            convert hb using 1
            all_goals norm_num [RectangularGrid.sectionPrism]
          · have hm2 : 2 ≤ m := by omega
            exact (G.baseGrid).grid_prism_stability_inductive (G.layerOccupancy A j) hm2
              (fun H B hv => ih m (Nat.lt_succ_self m) hm2 H B hv)
              hpj (G.sectionMass_eq_baseVolume A j).symm
        have ha := G.alpha_le_anchorPrism_add A hvol jstar hM hmax
        simpa only [Nat.cast_add, Nat.cast_one] using htarget hp ha

/-- The arbitrary-volume finite-grid theorem, with the volume-matched cube. -/
theorem finite_grid_stability : FiniteGridStability :=
  finiteGridStability_of_unit unit_grid_stability

end CubeWulff
