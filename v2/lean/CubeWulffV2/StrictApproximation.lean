module

public import CubeWulffV2.GridRecovery
public import CubeWulffV2.GridDistributionalPerimeter
public import CubeWulffV2.DilationContinuity
public import CubeWulffV2.PerimeterSemicontinuity
public import CubeWulffV2.PerimeterScaling

@[expose] public section

/-! Strict approximation by finite unions of cubes (Lemma 4 of the manuscript). -/

namespace CubeWulffV2

open MeasureTheory Filter
open scoped Topology ENNReal symmDiff

private theorem tendsto_symmDiff_volume {n : ℕ} {E : Set (Space n)} {F : ℕ → Set (Space n)}
    (hE : volume E ≠ ⊤) (hF : ∀ k, volume (F k) ≠ ⊤)
    (h : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k => volume (F k ∆ E)) atTop (𝓝 0) := by
  have hfinite k := measure_symmDiff_ne_top (hF k) hE
  simpa only [ENNReal.ofReal_toReal (hfinite _), ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

/-- Lemma 4, including strict convergence of the distributional perimeter and
exact unit volume for every approximant when the target has unit volume. -/
theorem lemmaSix {n : ℕ} (hn : 0 < n) {E : Set (Space n)}
    (hE : HasFinitePerimeter E) (hfinite : volume E ≠ ⊤) :
    ∃ F : ℕ → Set (Space n),
      (∀ k, IsFiniteCubeUnion (F k) ∧ HasFinitePerimeter (F k)) ∧
      Tendsto (fun k => volume (F k ∆ E)) atTop (𝓝 0) ∧
      Tendsto (fun k => perimeter (F k)) atTop (𝓝 (perimeter E)) ∧
      (volume E = 1 → ∀ k, volume (F k) = 1) := by
  classical
  let ε (k : ℕ) := min (1 / ((k : ℝ) + 1)) (1 / 2)
  have hεpos k : 0 < ε k := by dsimp [ε]; positivity
  have hεlt k : ε k < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun k => (hεpos k).le) (fun _ => min_le_left _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  choose G A hcubes hdist hface using
    (fun k => exists_uniform_cube_approximation hn hE hfinite (hεpos k) (hεlt k))
  let F := fun k => (G k).realize (A k)
  have hF k : HasFinitePerimeter (F k) := (G k).hasFinitePerimeter_realize (A k)
  have hFfin k : volume (F k) ≠ ⊤ := (G k).volume_realize_ne_top (A k)
  have hD := squeeze_zero (fun k => @ENNReal.toReal_nonneg (volume (F k ∆ E))) hdist hε
  have hP : Tendsto (fun k => perimeter (F k)) atTop (𝓝 (perimeter E)) := by
    apply perimeter_tendsto_of_recovery hE hF (fun k => measure_symmDiff_ne_top (hFfin k) hfinite) hD hε
    intro k
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((G k).perimeterENN_realize_le_facePerimeter (A k))
    rw [ENNReal.toReal_ofReal ((G k).facePerimeter_nonneg (A k))] at h
    exact h.trans (hface k)
  by_cases hu : volume E = 1
  · -- The selected grids have volumes tending to one. Rescale each grid by
    -- its own positive normalization factor and retain both limits.
    let v := fun k => (volume (F k)).toReal
    have hvdist k : |v k - 1| ≤ (volume (F k ∆ E)).toReal := by
      have h := abs_measureReal_sub_le_measureReal_symmDiff' (hF k).1 hE.1 (hFfin k) hfinite
      simpa only [v, Measure.real, hu, ENNReal.toReal_one] using h
    have hvpos k : 0 < v k := by
      have hlo := (abs_le.mp ((hvdist k).trans (hdist k))).1
      linarith [hεlt k]
    have hv : Tendsto v atTop (𝓝 1) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun k => abs_nonneg (v k - 1)) hvdist hD
    let c := fun k => (v k) ^ (-(n : ℝ)⁻¹)
    have hcpos k : 0 < c k := Real.rpow_pos_of_pos (hvpos k) _
    have hc : Tendsto c atTop (𝓝 1) := by
      simpa [c] using hv.rpow_const (p := -(n : ℝ)⁻¹) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
    let H := fun k => dilateSet (c k) (F k)
    have hvol k : volume (H k) = 1 := by
      change volume (dilateSet (c k) ((G k).realize (A k))) = 1
      rw [← (G k).realize_scale_eq_dilateSet (hcpos k) (A k)]
      exact (G k).volume_normalized_realize hn (A k) (hvpos k)
    refine ⟨H, fun k => ⟨(hcubes k).dilateSet (hcpos k), (hF k).dilateSet hn (hcpos k)⟩,
      tendsto_symmDiff_volume hfinite (fun k => by rw [hvol]; norm_num)
        (tendsto_volume_symmDiff_dilateSet_of_tendsto hE.1 hfinite hFfin hD hcpos hc), ?_,
      fun _ => hvol⟩
    have hcpow : Tendsto (fun k => c k ^ (n - 1)) atTop (𝓝 1) := by simpa using hc.pow (n - 1)
    simpa only [H, perimeter_dilateSet hn (hcpos _), one_mul] using hcpow.mul hP
  · exact ⟨F, fun k => ⟨hcubes k, hF k⟩, tendsto_symmDiff_volume hfinite hFfin hD, hP,
      fun he => (hu he).elim⟩

end CubeWulffV2
