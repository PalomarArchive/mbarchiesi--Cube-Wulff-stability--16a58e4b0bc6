module

public import CubeWulffV2.GridDensity
public import CubeWulffV2.FiniteCubeUnion
public import CubeWulffV2.UniformBoundaryCost
public import CubeWulffV2.UniformGridTail
public import CubeWulffV2.GridThresholdSelection
public import CubeWulffV2.GridRecoveryConstruction

@[expose] public section

/-! Actual finite-grid recovery for arbitrary unit-volume sets of finite
anisotropic perimeter. The grids may grow while their meshes shrink. -/

namespace CubeWulffV2
open MeasureTheory
open scoped symmDiff
open RectangularGrid

/-- Concrete cubical grids approximate any finite-volume set from above in
face perimeter and in measure, with the same error tolerance. -/
theorem exists_uniform_cube_approximation {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} (hE : HasFinitePerimeter E) (hEfin : volume E ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (G : RectangularGrid n) (A : Finset G.Index),
      IsFiniteCubeUnion (G.realize A) ∧
      (volume (G.realize A ∆ E)).toReal ≤ ε ∧
      G.facePerimeter A ≤ perimeter E + ε := by
  have hP : 0 ≤ perimeter E := ENNReal.toReal_nonneg
  let ρ := ε ^ 2 / (4 * (perimeter E + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨δ, R, hδ, hR, hdense⟩ := uniform_grid_density hE.1 hEfin hρ
  let h := δ / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hhδ : h < δ := by dsimp [h]; linarith
  have htailpos : 0 < ε * h / (2 * (n : ℝ)) := by positivity
  obtain ⟨m, hbig, htail⟩ := exists_uniformInnerBox_small_tail E hE.1 hEfin hh htailpos R
  let origin : Space n := fun _ => -((m : ℝ) * h / 2)
  let G := uniform n m h hh origin
  obtain ⟨B, hB⟩ := hdense h hh hhδ m hbig
  have hPavg : (∫ t in Set.Ioo (0 : ℝ) 1,
      G.facePerimeter (G.thresholdOccupancy E t)) ≤ perimeter E + ε / 2 := by
    have hbound := uniform_integral_facePerimeter_le_perimeter_add_tail
      (m := m) hh origin hE (lt_top_iff_ne_top.mpr hEfin)
    have hcost : (n : ℝ) / h *
        (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal ≤ ε / 2 := by
      calc
        _ ≤ (n : ℝ) / h * (ε * h / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left htail.le (by positivity)
        _ = ε / 2 := by field_simp
    exact hbound.trans (add_le_add_right hcost _)
  have herr : (∫ t in Set.Ioo (0 : ℝ) 1,
      (volume (E ∆ G.realize (G.thresholdOccupancy E t))).toReal) ≤
        ε ^ 2 / (2 * (perimeter E + 1)) := by
    have hb := G.integral_threshold_error_le_twice_gridDistance hE.1 hEfin B
    calc
      _ ≤ 2 * (volume (E ∆ G.realize B)).toReal := hb
      _ ≤ 2 * ρ := mul_le_mul_of_nonneg_left hB.le (by norm_num)
      _ = _ := by dsimp [ρ]; field_simp; try ring
  obtain ⟨A, hAdist, hAface⟩ :=
    G.exists_threshold_approximation_finite hE.1 hEfin hε hε1 hPavg herr
  exact ⟨G, A, isFiniteCubeUnion_uniform_realize hh origin A, hAdist, hAface⟩

/-- Approximation with the exact one-sided face-perimeter bound needed by the
limit passage. No boundedness or boundary regularity is imposed on the set. -/
theorem exists_grid_approximation {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} (hE : HasFinitePerimeter E) (hvol : volume E = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : RectangularGrid n) (A : Finset G.Index),
      0 < (volume (G.realize A)).toReal ∧
      (volume (G.realize A ∆ E)).toReal ≤ ε ∧
      G.facePerimeter A ≤ perimeter E + ε := by
  let ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hEfin : volume E ≠ ⊤ := by simp [hvol]
  obtain ⟨G, A, _, hAdist, hAface⟩ := exists_uniform_cube_approximation hn hE hEfin hε' hε'1
  have hm := abs_measureReal_sub_le_measureReal_symmDiff'
    (G.measurableSet_realize A).nullMeasurableSet hE.1 (G.volume_realize_ne_top A) hEfin
  simp only [Measure.real, hvol, ENNReal.toReal_one] at hm
  have hlow := (abs_le.mp (hm.trans hAdist)).1
  have hApos : 0 < (volume (G.realize A)).toReal := by linarith
  exact ⟨G, A, hApos, hAdist.trans (min_le_left _ _),
    hAface.trans (add_le_add_right (min_le_left _ _) _)⟩

/-- Existence of the complete recovery sequence, including positive volume,
volume-matched radii, convergence in measure, and the upper face bound. -/
theorem gridRecovery {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} (hE : HasFinitePerimeter E) (hvol : volume E = 1) :
    Nonempty (GridRecovery n E) :=
  gridRecovery_of_approximations hn hE.1 hvol (exists_grid_approximation hn hE hvol)

end CubeWulffV2
