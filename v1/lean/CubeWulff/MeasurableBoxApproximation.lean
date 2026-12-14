module

public import CubeWulff.BoxUnionGrid
public import CubeWulff.DilationContinuity
public import CubeWulff.GridDensity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Approximation of finite-volume sections by open box unions with exact volume. -/

namespace CubeWulff

open MeasureTheory Filter Set
open scoped Topology symmDiff

private theorem isFiniteBoxUnion_empty (n : ℕ) : IsFiniteBoxUnion (∅ : Set (Space n)) := by
  exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩

private theorem exists_isFiniteBoxUnion_close {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hfin : volume E ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set (Space n), IsFiniteBoxUnion F ∧ (volume (F ∆ E)).toReal ≤ ε := by
  obtain ⟨δ, R, hδ, _, hmesh⟩ := RectangularGrid.uniform_grid_density hE hfin hε
  let h := δ / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hhδ : h < δ := by dsimp [h]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((R + 1) * 2 / h)
  have hbig : R + 1 ≤ (m : ℝ) * h / 2 := by
    have := (div_lt_iff₀ hh).mp hm
    linarith
  obtain ⟨B, hB⟩ := hmesh h hh hhδ m hbig
  let G := RectangularGrid.uniform n m h hh (fun _ => -((m : ℝ) * h / 2))
  exact ⟨G.realize B, G.isFiniteBoxUnion_realize B,
    by simpa only [symmDiff_comm] using hB.le⟩

/-- Every finite-volume Lebesgue-measurable set admits approximation in
symmetric-difference volume by finite unions of bounded open boxes of the same volume. -/
theorem exists_isFiniteBoxUnion_approximation {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hfin : volume E ≠ ⊤) :
    ∃ F : ℕ → Set (Space n), (∀ k, IsFiniteBoxUnion (F k)) ∧
      (∀ k, volume (F k) = volume E) ∧
      Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0) := by
  classical
  by_cases hzero : volume E = 0
  · exact ⟨fun _ => ∅, fun _ => isFiniteBoxUnion_empty n,
      fun _ => by simp [hzero], by simp [symmDiff_of_le (empty_subset E), hzero]⟩
  cases n with
  | zero =>
    have hne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro hempty
      exact hzero (by simp [hempty]))
    have huniv : E = univ := by
      obtain ⟨x, hx⟩ := hne
      exact Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    have hBox : IsFiniteBoxUnion E := by
      refine ⟨1, fun _ => 0, fun _ => 0, ?_⟩
      ext x
      simp [huniv, openBox, Set.mem_pi]
    exact ⟨fun _ => E, fun _ => hBox, fun _ => rfl, by simp⟩
  | succ n =>
    let v := (volume E).toReal
    have hv : 0 < v := ENNReal.toReal_pos hzero hfin
    let ε (k : ℕ) := min (1 / ((k : ℝ) + 1)) (v / 2)
    have hεpos k : 0 < ε k := by dsimp [ε]; positivity
    have hε : Tendsto ε atTop (𝓝 0) :=
      squeeze_zero (fun k => (hεpos k).le) (fun _ => min_le_left _ _)
        tendsto_one_div_add_atTop_nhds_zero_nat
    choose F hF hdist using fun k => exists_isFiniteBoxUnion_close hE hfin (hεpos k)
    have hFfin k : volume (F k) ≠ ⊤ := (hF k).volume_ne_top
    have hD : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0) :=
      squeeze_zero (fun _ => ENNReal.toReal_nonneg) hdist hε
    let w k := (volume (F k)).toReal
    have hwdist k : |w k - v| ≤ (volume (F k ∆ E)).toReal :=
      abs_measureReal_sub_le_measureReal_symmDiff' (hF k).measurableSet.nullMeasurableSet
        hE (hFfin k) hfin
    have hwpos k : 0 < w k := by
      have hlo := (abs_le.mp ((hwdist k).trans (hdist k))).1
      linarith [min_le_right (1 / ((k : ℝ) + 1)) (v / 2)]
    have hw : Tendsto w atTop (𝓝 v) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun _ => abs_nonneg _) hwdist hD
    let c k := (v / w k) ^ ((↑(n + 1) : ℝ)⁻¹)
    have hcpos k : 0 < c k := Real.rpow_pos_of_pos (div_pos hv (hwpos k)) _
    have hc : Tendsto c atTop (𝓝 1) := by
      have hratio : Tendsto (fun k => v / w k) atTop (𝓝 1) := by
        have hconst : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
        simpa only [Pi.div_def, div_self hv.ne'] using hconst.div hw hv.ne'
      simpa only [c, Real.one_rpow] using hratio.rpow_const
        (p := ((↑(n + 1) : ℝ)⁻¹)) (Or.inl one_ne_zero)
    let H k := dilateSet (c k) (F k)
    have hvol k : volume (H k) = volume E := by
      have hpow : c k ^ (n + 1) = v / w k :=
        Real.rpow_inv_natCast_pow (div_pos hv (hwpos k)).le (Nat.succ_ne_zero n)
      change volume (dilateSet (c k) (F k)) = volume E
      rw [volume_dilateSet (hcpos k), hpow, ← ENNReal.ofReal_toReal (hFfin k),
        ← ENNReal.ofReal_mul (div_pos hv (hwpos k)).le]
      change ENNReal.ofReal (v / w k * w k) = volume E
      rw [div_mul_cancel₀ _ (hwpos k).ne']
      exact ENNReal.ofReal_toReal hfin
    exact ⟨H, fun k => (hF k).dilateSet (hcpos k), hvol,
      tendsto_volume_symmDiff_dilateSet_of_tendsto hE hfin hFfin hD hcpos hc⟩

end CubeWulff
