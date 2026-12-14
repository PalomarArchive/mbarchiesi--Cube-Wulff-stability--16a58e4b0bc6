module

public import CubeWulffV2.SetScaling
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-! Continuity in symmetric-difference volume under dilations with factors tending to one. -/

namespace CubeWulffV2

open MeasureTheory Filter Set
open scoped Topology symmDiff

private theorem volume_dilateSet_ne_top {n : ℕ} {E : Set (Space n)}
    (hfin : volume E ≠ ⊤) {a : ℝ} (ha : 0 < a) :
    volume (dilateSet a E) ≠ ⊤ := by
  rw [volume_dilateSet ha]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

/-- A compact core of an open set stays inside its dilations for factors close to one. -/
private theorem eventually_subset_dilate_open {n : ℕ} {K U : Set (Space n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℕ → ℝ}
    (hc1 : Tendsto c atTop (𝓝 1)) :
    ∀ᶠ k in atTop, K ⊆ dilateSet (c k) U := by
  let idMap := ContinuousMap.id (Space n)
  have hcinv : Tendsto (fun k => (c k)⁻¹) atTop (𝓝 1) := by
    simpa using hc1.inv₀ one_ne_zero
  have hmaps : Tendsto (fun k => (c k)⁻¹ • idMap) atTop (𝓝 idMap) := by
    simpa using hcinv.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => idMap) atTop (𝓝 idMap))
  filter_upwards [hmaps.eventually (ContinuousMap.eventually_mapsTo hK hU
    (show MapsTo idMap K U from hKU))] with k hk
  intro x hx
  have h : (c k)⁻¹ • x ∈ U := hk hx
  simpa [dilateSet, Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

private theorem tendsto_volume_symmDiff_dilate_open {n : ℕ} {U : Set (Space n)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc1 : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun k => (volume (dilateSet (c k) U ∆ U)).toReal) atTop (𝓝 0) := by
  have hvol : Tendsto (fun k => (volume (dilateSet (c k) U)).toReal) atTop
      (𝓝 (volume U).toReal) := by
    simp_rw [volume_dilateSet_real (hc _)]
    simpa using (hc1.pow n).mul_const (volume U).toReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hKU, hK, hdiff⟩ := hU.measurableSet.exists_isCompact_sdiff_lt hfin
    (ENNReal.ofReal_ne_zero_iff.mpr (show 0 < ε / 4 by positivity))
  have hsmall := ENNReal.toReal_lt_of_lt_ofReal hdiff
  change volume.real (U \ K) < ε / 4 at hsmall
  rw [measureReal_sdiff hKU hK.isClosed.measurableSet hfin] at hsmall
  filter_upwards [eventually_subset_dilate_open hK hU hKU hc1,
    hvol.eventually_lt_const (show (volume U).toReal < (volume U).toReal + ε / 2 by linarith)]
    with k hk hclose
  have hfin' := volume_dilateSet_ne_top hfin (hc k)
  have htriangle := measureReal_symmDiff_le (μ := volume) (s := dilateSet (c k) U)
    (t := K) U hfin' (measure_ne_top_of_subset hKU hfin)
  rw [symmDiff_of_ge hk, symmDiff_of_le hKU,
    measureReal_sdiff hk hK.isClosed.measurableSet hfin',
    measureReal_sdiff hKU hK.isClosed.measurableSet hfin] at htriangle
  simp only [Measure.real] at htriangle hsmall
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
    (show (volume (dilateSet (c k) U ∆ U)).toReal < ε by linarith)

/-- Homotheties tending to the identity preserve any fixed finite-volume set in
the limit, in the metric given by symmetric-difference volume. -/
theorem tendsto_volume_symmDiff_dilateSet {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hfin : volume E ≠ ⊤) {c : ℕ → ℝ}
    (hc : ∀ k, 0 < c k) (hc1 : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun k => (volume (dilateSet (c k) E ∆ E)).toReal) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k => c k ^ n) atTop (𝓝 1) := by simpa using hc1.pow n
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU, hUfin, hUE⟩ := hE.exists_isOpen_symmDiff_lt hfin
    (ENNReal.ofReal_ne_zero_iff.mpr (show 0 < ε / 8 by positivity))
  have hsmall := ENNReal.toReal_lt_of_lt_ofReal hUE
  have hconv := tendsto_volume_symmDiff_dilate_open hU hUfin.ne hc hc1
  filter_upwards [hpow.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    hconv.eventually_lt_const (show 0 < ε / 2 by positivity)] with k hck hdist
  have hfinE := volume_dilateSet_ne_top hfin (hc k)
  have hfinU := volume_dilateSet_ne_top hUfin.ne (hc k)
  have h₁ := measureReal_symmDiff_le (μ := volume) (s := dilateSet (c k) E)
    (t := dilateSet (c k) U) E hfinE hfinU
  have h₂ := measureReal_symmDiff_le (μ := volume) (s := dilateSet (c k) U)
    (t := U) E hfinU hUfin.ne
  simp only [Measure.real] at h₁ h₂
  rw [← dilateSet_symmDiff, volume_dilateSet_real (hc k), symmDiff_comm E U] at h₁
  have herror := mul_le_mul_of_nonneg_right hck.le (show 0 ≤ (volume (U ∆ E)).toReal from
    ENNReal.toReal_nonneg)
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
    (show (volume (dilateSet (c k) E ∆ E)).toReal < ε by linarith)

/-- Approximation in measure survives simultaneous dilations tending to the identity. -/
theorem tendsto_volume_symmDiff_dilateSet_of_tendsto {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hfin : volume E ≠ ⊤) {F : ℕ → Set (Space n)}
    (hfinF : ∀ k, volume (F k) ≠ ⊤)
    (hF : Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc1 : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun k => (volume (dilateSet (c k) (F k) ∆ E)).toReal) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k => c k ^ n) atTop (𝓝 1) := by simpa using hc1.pow n
  have hsum := (hpow.mul hF).add (tendsto_volume_symmDiff_dilateSet hE hfin hc hc1)
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ (by simpa using hsum)
  intro k
  have h := measureReal_symmDiff_le (μ := volume) (s := dilateSet (c k) (F k))
    (t := dilateSet (c k) E) E (volume_dilateSet_ne_top (hfinF k) (hc k))
      (volume_dilateSet_ne_top hfin (hc k))
  simpa only [Measure.real, ← dilateSet_symmDiff, volume_dilateSet_real (hc k)] using h

end CubeWulffV2
