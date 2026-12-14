module

public import CubeWulffV2.RecoveryAnalytic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

/-! Lower semicontinuity of the distributional perimeter under convergence in
symmetric-difference volume. Fatou's lemma for the finite set of coordinate
directions allows the directional variations to be infinite. -/

namespace CubeWulffV2
open Set MeasureTheory Filter
open scoped ENNReal symmDiff Topology

private theorem abs_setIntegral_sub_le_symmDiff {n : ℕ} {S T : Set (Space n)}
    (hS : NullMeasurableSet S volume) (hT : NullMeasurableSet T volume)
    (hfin : volume (S ∆ T) ≠ ∞) {f : Space n → ℝ} (hf : Integrable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    |(∫ x in S, f x) - ∫ x in T, f x| ≤ (2 * C) * (volume (S ∆ T)).toReal := by
  have hbound (U : Set (Space n)) (hU : U ⊆ S ∆ T) :
      |∫ x in U, f x| ≤ C * (volume (S ∆ T)).toReal := by
    have hu := (measure_ne_top_of_subset hU hfin).lt_top
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) hu
      (fun x (_ : x ∈ U) => (Real.norm_eq_abs _).symm ▸ hb x)
    exact (Real.norm_eq_abs _ ▸ h).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono hU hfin) hC)
  have hs := hbound (S \ (S ∩ T)) (by intro x; simp only [Set.mem_sdiff,
    Set.mem_inter_iff, Set.mem_symmDiff]; tauto)
  have ht := hbound (T \ (S ∩ T)) (by intro x; simp only [Set.mem_sdiff,
    Set.mem_inter_iff, Set.mem_symmDiff]; tauto)
  rw [setIntegral_sdiff₀ (hS.inter hT) hf.integrableOn inter_subset_left] at hs
  rw [setIntegral_sdiff₀ (hS.inter hT) hf.integrableOn inter_subset_right] at ht
  rw [abs_le] at hs ht ⊢
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- Integrating a fixed coordinate test against the indicator is continuous
in the symmetric-difference distance. -/
theorem tendsto_perimeterTest_integral {n : ℕ} {E : Set (Space n)} {F : ℕ → Set (Space n)}
    (hE : NullMeasurableSet E volume) (hF : ∀ k, NullMeasurableSet (F k) volume)
    (hfin : ∀ k, volume (F k ∆ E) ≠ ∞)
    (hconv : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0))
    (i : Fin n) (φ : PerimeterTest n) :
    Tendsto (fun k => ∫ x in F k, (fderiv ℝ φ.val x) (Pi.single i 1))
      atTop (𝓝 (∫ x in E, (fderiv ℝ φ.val x) (Pi.single i 1))) := by
  obtain ⟨C, hC, hb, hf⟩ := perimeterTest_deriv_bound i φ
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
    (by simpa using hconv.const_mul (2 * C))
  rw [Real.dist_eq]
  exact abs_setIntegral_sub_le_symmDiff (hF k) hE (hfin k) hf hC hb

/-- Sequential lower semicontinuity, in extended reals. No perimeter
finiteness assumption is needed for the limit or the approximants. -/
theorem perimeterENN_le_liminf {n : ℕ} {E : Set (Space n)} {F : ℕ → Set (Space n)}
    (hE : NullMeasurableSet E volume) (hF : ∀ k, NullMeasurableSet (F k) volume)
    (hfin : ∀ k, volume (F k ∆ E) ≠ ∞)
    (hconv : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0)) :
    perimeterENN E ≤ liminf (fun k => perimeterENN (F k)) atTop := by
  have hdir (i : Fin n) : directionalVariation E i ≤
      liminf (fun k => directionalVariation (F k) i) atTop := by
    apply iSup_le
    intro φ
    have htest := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_perimeterTest_integral hE hF hfin hconv i φ).abs
    exact htest.liminf_eq.symm.le.trans (liminf_le_liminf
      (Eventually.of_forall fun k => testIntegral_le_directionalVariation (F k) i φ))
  have hFatou := lintegral_liminf_le (μ := Measure.count) (u := atTop)
    (f := fun (k : ℕ) (i : Fin n) => directionalVariation (F k) i)
    (fun _ => measurable_of_countable _)
  simp only [lintegral_count, tsum_fintype] at hFatou
  have hsum := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdir i)).trans hFatou
  let d : ℕ → ℝ≥0∞ := fun k => ∑ i, directionalVariation (F k) i
  have hmul := ENNReal.le_liminf_mul (f := atTop) (u := d) (v := fun _ => (2 : ℝ≥0∞)⁻¹)
  simp only [liminf_const] at hmul
  calc
    perimeterENN E = (∑ i, directionalVariation E i) * (2 : ℝ≥0∞)⁻¹ := by
      rw [perimeterENN, div_eq_mul_inv]
    _ ≤ liminf d atTop * (2 : ℝ≥0∞)⁻¹ := by gcongr
    _ ≤ _ := by simpa only [perimeterENN, div_eq_mul_inv, Pi.mul_def, d] using hmul

/-- A convergent upper estimate on the perimeters of an approximating sequence
bounds the perimeter of the limit. -/
theorem perimeter_le_of_tendsto_upper_bound {n : ℕ} {E : Set (Space n)}
    {F : ℕ → Set (Space n)} (hE : HasFinitePerimeter E) (hF : ∀ k, HasFinitePerimeter (F k))
    (hfin : ∀ k, volume (F k ∆ E) ≠ ∞)
    (hconv : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0))
    {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) (hle : ∀ k, perimeter (F k) ≤ u k) :
    perimeter E ≤ L := by
  have hL : 0 ≤ L := le_of_tendsto_of_tendsto' tendsto_const_nhds hu
    (fun k => ENNReal.toReal_nonneg.trans (hle k))
  have hupper k : perimeterENN (F k) ≤ ENNReal.ofReal (u k) := by
    rw [← ENNReal.ofReal_toReal (hF k).2.ne]
    exact ENNReal.ofReal_le_ofReal (hle k)
  have h := (perimeterENN_le_liminf hE.1 (fun k => (hF k).1) hfin hconv).trans
    (liminf_le_liminf (Eventually.of_forall hupper))
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp hu
  have h' := h.trans_eq ht.liminf_eq
  simpa only [perimeter, ENNReal.toReal_ofReal hL] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h'

/-- A one-sided recovery bound and convergence in symmetric difference give
convergence of the actual anisotropic perimeters. -/
theorem perimeter_tendsto_of_recovery {n : ℕ} {E : Set (Space n)}
    {F : ℕ → Set (Space n)} (hE : HasFinitePerimeter E) (hF : ∀ k, HasFinitePerimeter (F k))
    (hfin : ∀ k, volume (F k ∆ E) ≠ ∞)
    (hconv : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hle : ∀ k, perimeter (F k) ≤ perimeter E + ε k) :
    Tendsto (fun k => perimeter (F k)) atTop (𝓝 (perimeter E)) := by
  have hupper k : perimeterENN (F k) ≤ ENNReal.ofReal (perimeter E + ε k) := by
    rw [← ENNReal.ofReal_toReal (hF k).2.ne]
    exact ENNReal.ofReal_le_ofReal (hle k)
  have h : Tendsto (fun k => ENNReal.ofReal (perimeter E + ε k)) atTop (𝓝 (perimeterENN E)) := by
    have hu : Tendsto (fun k => perimeter E + ε k) atTop (𝓝 (perimeter E)) := by
      simpa using hε.const_add (perimeter E)
    have hh : Tendsto (fun k => ENNReal.ofReal (perimeter E + ε k)) atTop
        (𝓝 (ENNReal.ofReal (perimeter E))) := (ENNReal.continuous_ofReal.tendsto _).comp hu
    simpa only [perimeter, ENNReal.ofReal_toReal hE.2.ne] using hh
  have ht : Tendsto (fun k => perimeterENN (F k)) atTop (𝓝 (perimeterENN E)) :=
    tendsto_of_le_liminf_of_limsup_le
      (perimeterENN_le_liminf hE.1 (fun k => (hF k).1) hfin hconv)
      ((limsup_le_limsup (Eventually.of_forall hupper)).trans_eq h.limsup_eq)
  exact (ENNReal.continuousAt_toReal hE.2.ne).tendsto.comp ht

end CubeWulffV2
