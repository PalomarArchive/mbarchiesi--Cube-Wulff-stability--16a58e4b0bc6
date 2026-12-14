module

public import CubeWulff.BoxStackGrid
public import CubeWulff.MeasurableBoxApproximation
public import CubeWulff.MeasurableStackVolume
public import CubeWulff.SectionJumpMismatch

@[expose] public section

/-! Section gluing for finite stacks with arbitrary null-measurable sections. -/

namespace CubeWulff

open MeasureTheory Filter Set
open scoped symmDiff Topology

private theorem tendsto_alpha_of_volume_symmDiff {n : ℕ} {E : Set (Space n)}
    {F : ℕ → Set (Space n)} (hE : volume E = 1) (hF : ∀ k, volume (F k) = 1)
    (hdist : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k => alpha n (F k)) atTop (𝓝 (alpha n E)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 hdist ε hε] with k hk
  rw [Real.dist_eq] at hk ⊢
  rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hk
  exact (alpha_lipschitz n (hF k) hE).trans_lt hk

private theorem tendsto_prismAsymmetryMeanSq {m N : ℕ} {R : Fin N → Set (Space m)}
    {S : ℕ → Fin N → Set (Space m)} (a : Fin (N + 1) → ℝ)
    (hR : ∀ j, NullMeasurableSet (R j) volume) (hfin : ∀ j, volume (R j) ≠ ⊤)
    (hS : ∀ k j, NullMeasurableSet (S k j) volume)
    (hvol : ∀ k j, volume (S k j) = volume (R j))
    (hdist : ∀ j, Tendsto (fun k => (volume (S k j ∆ R j)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k => boxStackPrismAsymmetryMeanSq (S k) a) atTop
      (𝓝 (boxStackPrismAsymmetryMeanSq R a)) := by
  unfold boxStackPrismAsymmetryMeanSq
  apply tendsto_finsetSum
  intro j _
  simp only [hvol]
  let p := (volume (R j)).toReal
  change Tendsto (fun k => (a j.succ - a j.castSucc) * p *
    alpha (m + 1) (prism m (S k j) 0 p⁻¹) ^ 2) atTop
      (𝓝 ((a j.succ - a j.castSucc) * p * alpha (m + 1) (prism m (R j) 0 p⁻¹) ^ 2))
  by_cases hp : p = 0
  · simp [hp]
  have hp_pos : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
  have hunit {B : Set (Space m)} (hB : NullMeasurableSet B volume)
      (hv : volume B = volume (R j)) : volume (prism m B 0 p⁻¹) = 1 := by
    have hpvol : ENNReal.ofReal p = volume (R j) := ENNReal.ofReal_toReal (hfin j)
    rw [volume_prism m B 0 p⁻¹ hB, hv, ← hpvol, sub_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp]
    norm_num
  have hprismDist (k : ℕ) :
      (volume (prism m (S k j) 0 p⁻¹ ∆ prism m (R j) 0 p⁻¹)).toReal =
        p⁻¹ * (volume (S k j ∆ R j)).toReal := by
    rw [volume_prism_symmDiff m _ _ _ _ (hS k j) (hR j), sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hp_pos.le)]
  have hprism := tendsto_alpha_of_volume_symmDiff (hunit (hR j) rfl)
    (fun k => hunit (hS k j) (hvol k j)) (by
      simpa only [hprismDist, mul_zero] using (hdist j).const_mul p⁻¹)
  exact (hprism.pow 2).const_mul _

/-- Lemma 4 for arbitrary null-measurable sections of finite volume, with any maximal
positive section. The interface mismatch is computed from the vertical jumps. -/
theorem measurableSection_gluing_at_max {m N : ℕ} (R : Fin (N + 1) → Set (Space m))
    (a : Fin (N + 2) → ℝ) (ha : StrictMono a)
    (hR : ∀ j, NullMeasurableSet (R j) volume) (hfin : ∀ j, volume (R j) ≠ ⊤)
    (hvol : volume (boxStack R a) = 1) (jstar : Fin (N + 1))
    (hM : 0 < (volume (R jstar)).toReal)
    (hmax : ∀ j, (volume (R j)).toReal ≤ (volume (R jstar)).toReal) :
    let M := (volume (R jstar)).toReal
    let H := boxStackPrismAsymmetryMeanSq R a
    let V := sectionJumpMismatch R a
    let α := alpha (m + 1) (boxStack R a)
    0 ≤ V ∧ α ≤ Real.sqrt H + 18 * V / M ∧ α ^ 2 ≤ H + 72 * V / M ∧
      (1 / 2 ≤ M → α ^ 2 ≤ H + 144 * V) := by
  choose B hB hBvol hBdist using
    fun j => exists_isFiniteBoxUnion_approximation (hR j) (hfin j)
  let S (k : ℕ) (j : Fin (N + 1)) := B j k
  have hS (k : ℕ) (j : Fin (N + 1)) : NullMeasurableSet (S k j) volume :=
    (hB j k).measurableSet.nullMeasurableSet
  have hSvol (k : ℕ) (j : Fin (N + 1)) : volume (S k j) = volume (R j) :=
    hBvol j k
  have hSdist (j : Fin (N + 1)) :
      Tendsto (fun k => (volume (S k j ∆ R j)).toReal) atTop (𝓝 0) := hBdist j
  have hstack (k : ℕ) : volume (boxStack (S k) a) = 1 := by
    rw [volume_boxStack (S k) a ha (hS k), ← hvol, volume_boxStack R a ha hR]
    simp only [hSvol]
  have hstackDist :
      Tendsto (fun k => (volume (boxStack (S k) a ∆ boxStack R a)).toReal) atTop (𝓝 0) := by
    have hstackDistance (k : ℕ) :
        (volume (boxStack (S k) a ∆ boxStack R a)).toReal =
          ∑ j, (a j.succ - a j.castSucc) * (volume (S k j ∆ R j)).toReal := by
      rw [volume_boxStack_symmDiff (S k) R a ha (hS k) hR, ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
          (sub_nonneg.mpr (ha.monotone (Fin.castSucc_le_succ j)))]
      · intro j _
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top_of_subset
          symmDiff_subset_union (measure_union_ne_top ?_ (hfin j)))
        exact (hSvol k j).trans_ne (hfin j)
    simp_rw [hstackDistance]
    have hdistSum :
        Tendsto (fun k => ∑ j, (a j.succ - a j.castSucc) * (volume (S k j ∆ R j)).toReal)
          atTop (𝓝 (∑ _ : Fin (N + 1), (0 : ℝ))) :=
      tendsto_finsetSum _ fun j _ => by
        simpa only [mul_zero] using (hSdist j).const_mul (a j.succ - a j.castSucc)
    simpa only [Finset.sum_const_zero] using hdistSum
  have hα := tendsto_alpha_of_volume_symmDiff hvol hstack hstackDist
  have hH := tendsto_prismAsymmetryMeanSq a hR hfin hS hSvol hSdist
  have hV := tendsto_sectionJumpMismatch a hfin hSvol hSdist
  have hest (k : ℕ) :
      let M := (volume (R jstar)).toReal
      let H := boxStackPrismAsymmetryMeanSq (S k) a
      let V := sectionJumpMismatch (S k) a
      let α := alpha (m + 1) (boxStack (S k) a)
      0 ≤ V ∧ α ≤ Real.sqrt H + 18 * V / M ∧ α ^ 2 ≤ H + 72 * V / M ∧
        (1 / 2 ≤ M → α ^ 2 ≤ H + 144 * V) := by
    have h := boxStack_gluing_at_max (S k) a ha (fun j => hB j k) (hstack k) jstar
      (by rwa [hSvol]) (fun j => by simpa only [hSvol] using hmax j)
    dsimp only at h ⊢
    simpa only [hSvol, boxStackInterfaceMismatch_eq_sectionJumpMismatch (S k) a ha
      (fun j => hB j k)] using h
  dsimp only
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hV (fun k => (hest k).1),
    le_of_tendsto_of_tendsto' hα
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hH).add ((hV.const_mul 18).div_const _))
      (fun k => (hest k).2.1),
    le_of_tendsto_of_tendsto' (hα.pow 2) (hH.add ((hV.const_mul 72).div_const _))
      (fun k => (hest k).2.2.1),
    fun hhalf => le_of_tendsto_of_tendsto' (hα.pow 2) (hH.add (hV.const_mul 144))
      (fun k => (hest k).2.2.2 hhalf)⟩

/-- Lemma 4 for a unit-volume stack, with the largest section mass computed from
the given sections. -/
theorem measurableSection_gluing {m N : ℕ} (R : Fin (N + 1) → Set (Space m))
    (a : Fin (N + 2) → ℝ) (ha : StrictMono a)
    (hR : ∀ j, NullMeasurableSet (R j) volume) (hfin : ∀ j, volume (R j) ≠ ⊤)
    (hvol : volume (boxStack R a) = 1) :
    let M := ⨆ j, (volume (R j)).toReal
    let H := boxStackPrismAsymmetryMeanSq R a
    let V := sectionJumpMismatch R a
    let α := alpha (m + 1) (boxStack R a)
    0 < M ∧ 0 ≤ V ∧ α ≤ Real.sqrt H + 18 * V / M ∧ α ^ 2 ≤ H + 72 * V / M ∧
      (1 / 2 ≤ M → α ^ 2 ≤ H + 144 * V) := by
  obtain ⟨jstar, hmax⟩ := Finite.exists_max (fun j => (volume (R j)).toReal)
  have hM : 0 < (volume (R jstar)).toReal := by
    by_contra! hnonpos
    have hzero (j : Fin (N + 1)) : volume (R j) = 0 := by
      have hreal : (volume (R j)).toReal = 0 :=
        le_antisymm ((hmax j).trans hnonpos) ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_toReal (hfin j), hreal, ENNReal.ofReal_zero]
    rw [volume_boxStack R a ha hR] at hvol
    simp [hzero] at hvol
  have hsup : (⨆ j, (volume (R j)).toReal) = (volume (R jstar)).toReal :=
    ciSup_eq_of_forall_le_of_forall_lt_exists_gt hmax (fun _ h => ⟨jstar, h⟩)
  dsimp only
  rw [hsup]
  exact ⟨hM, measurableSection_gluing_at_max R a ha hR hfin hvol jstar hM hmax⟩

end CubeWulff
