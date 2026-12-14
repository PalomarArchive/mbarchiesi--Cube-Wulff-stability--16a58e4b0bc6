module

public import CubeWulff.GridClassical
public import CubeWulff.GridScaling
public import CubeWulff.GridDeficit
public import CubeWulff.MaximalSection

@[expose] public section

/-! The classical Wulff inequality for the explicit face perimeter of
arbitrary rectangular grids. This is the nonnegative-deficit input used by
the quantitative dimension induction. -/

namespace CubeWulff.RectangularGrid

open MeasureTheory

theorem face_wulff : ∀ (n : ℕ), 1 ≤ n →
    ∀ (G : RectangularGrid n) (A : Finset G.Index),
    0 < (volume (G.realize A)).toReal →
    (n : ℝ) * (volume (G.realize A)).toReal ^ (1 - (n : ℝ)⁻¹) ≤ G.facePerimeter A := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro hn G A hv
    by_cases hm : m = 0
    · subst m
      simpa using G.facePerimeter_one_ge_one A hv
    · have hmpos : 1 ≤ m := by omega
      apply G.face_wulff_of_unit (Nat.succ_pos m) ?_ A hv
      intro H B hvol
      obtain ⟨jstar, hM, hmax⟩ := H.exists_maximal_section B hvol
      have hb := maximal_section_deficit_bound Finset.univ
        H.layerWidth (H.sectionMass B)
        (fun j => (H.baseGrid).facePerimeter (H.layerOccupancy B j)) hmpos hM
        (fun j _ => (H.layerWidth_pos j).le)
        (fun j _ => H.sectionMass_nonneg B j)
        (fun j _ => (H.baseGrid).facePerimeter_nonneg (H.layerOccupancy B j))
        (fun j _ => hmax j) (H.normalized_layer_mass B hvol)
        (sub_nonneg.mp (H.vertical_excess_nonneg B jstar))
        (fun j _ hp => by
          rw [H.sectionMass_eq_baseVolume] at hp ⊢
          exact ih hmpos H.baseGrid (H.layerOccupancy B j) hp)
      rw [← H.facePerimeter_eq_slices_add_runs] at hb
      have hg := g_nonneg hmpos hM
      simp only [Nat.cast_add, Nat.cast_one]
      linarith

theorem facePerimeter_ge_dim {n : ℕ} (hn : 1 ≤ n) (G : RectangularGrid n)
    (A : Finset G.Index) (hvol : volume (G.realize A) = 1) :
    (n : ℝ) ≤ G.facePerimeter A := by
  have hv : 0 < (volume (G.realize A)).toReal := by rw [hvol]; norm_num
  simpa [hvol] using face_wulff n hn G A hv

/-- The actual grid deficit controls the scalar deficit of any maximal
section. This supplies the small-maximal-section branch of stability. -/
theorem face_deficit_ge_g_of_maximal_section {m : ℕ} (hm : 1 ≤ m)
    (G : RectangularGrid (m + 1)) (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) (jstar : G.LayerIndex)
    (hM : 0 < G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar) :
    g m (G.sectionMass A jstar) ≤ G.facePerimeter A - ((m : ℝ) + 1) := by
  have hb := maximal_section_deficit_bound Finset.univ
    G.layerWidth (G.sectionMass A)
    (fun j => (G.baseGrid).facePerimeter (G.layerOccupancy A j)) hm hM
    (fun j _ => (G.layerWidth_pos j).le)
    (fun j _ => G.sectionMass_nonneg A j)
    (fun j _ => (G.baseGrid).facePerimeter_nonneg (G.layerOccupancy A j))
    (fun j _ => hmax j) (G.normalized_layer_mass A hvol)
    (sub_nonneg.mp (G.vertical_excess_nonneg A jstar))
    (fun j _ hp => by
      rw [G.sectionMass_eq_baseVolume] at hp ⊢
      exact face_wulff m hm G.baseGrid (G.layerOccupancy A j) hp)
  rwa [← G.facePerimeter_eq_slices_add_runs] at hb

theorem stability_of_small_maximal_section {m : ℕ} (hm : 1 ≤ m)
    (G : RectangularGrid (m + 1)) (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) (jstar : G.LayerIndex)
    (hM : 0 < G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar)
    (hsmall : G.sectionMass A jstar ≤ 1 / 2) :
    alpha (m + 1) (G.realize A) ^ 2 ≤
      72 * ((m : ℝ) + 1) * (G.facePerimeter A - ((m : ℝ) + 1)) := by
  have hdef := G.face_deficit_ge_g_of_maximal_section hm A hvol jstar hM hmax
  have hg := g_outside hm hM (Or.inl hsmall)
  have ha := alpha_le_two (m + 1) hvol
  have ha0 := alpha_nonneg (m + 1) (G.realize A)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc := c₀_lower
  have hmul := mul_le_mul_of_nonneg_left (hg.trans hdef)
    (show 0 ≤ 72 * ((m : ℝ) + 1) by positivity)
  nlinarith

end CubeWulff.RectangularGrid
