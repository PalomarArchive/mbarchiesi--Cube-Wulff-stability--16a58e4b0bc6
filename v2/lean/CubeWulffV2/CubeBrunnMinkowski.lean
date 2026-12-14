module

public import CubeWulffV2.ScaledAsymmetry
import CubeWulffV2.PrekopaLeindler.Induction
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

/-! The qualitative Brunn–Minkowski bound for Lebesgue-measurable representatives.
The scaling identity and the positive-volume argument are adapted from
`BrunnMinkowski/Core.lean` in EllipticRegularityLean by Scott Armstrong, Tuomo Kuusi and Amélie Loher
(original theorem `PDE.BrunnMinkowskiProof.brunn_minkowski_pos`,
Apache-2.0, revision 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002).
Here measurability of the sum follows from the open cube summand. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise

private theorem inv_pow_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    (α / (α + β))⁻¹ ^ n * α ^ n = (α + β) ^ n := by
  rw [← mul_pow]; congr 1; field_simp

private theorem brunnMinkowski_of_measurable_add {d : ℕ} (hd : 0 < d) {A B : Set (Space d)}
    (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hABm : MeasurableSet (A + B))
    (hAt : volume A ≠ ∞) (hBt : volume B ≠ ∞) (hA0 : volume A ≠ 0) (hB0 : volume B ≠ 0) :
    volume A ^ ((1 : ℝ) / d) + volume B ^ ((1 : ℝ) / d) ≤ volume (A + B) ^ ((1 : ℝ) / d) := by
  have hdne : d ≠ 0 := hd.ne'
  set a := (volume A).toReal
  set b := (volume B).toReal
  have hapos : 0 < a := ENNReal.toReal_pos hA0 hAt
  have hbpos : 0 < b := ENNReal.toReal_pos hB0 hBt
  have hVA : volume A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAt).symm
  have hVB : volume B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hBt).symm
  set α := a ^ ((1 : ℝ) / d) with hα_def
  set β := b ^ ((1 : ℝ) / d) with hβ_def
  have hα : 0 < α := Real.rpow_pos_of_pos hapos _
  have hβ : 0 < β := Real.rpow_pos_of_pos hbpos _
  have hαd : α ^ d = a := by rw [hα_def, one_div]; exact Real.rpow_inv_natCast_pow hapos.le hdne
  have hβd : β ^ d = b := by rw [hβ_def, one_div]; exact Real.rpow_inv_natCast_pow hbpos.le hdne
  have hc : 0 < α + β := add_pos hα hβ
  set l := α / (α + β) with hl
  have hl0 : 0 < l := div_pos hα hc
  have hl1 : l < 1 := by rw [hl, div_lt_one hc]; linarith
  have h1l : 1 - l = β / (β + α) := by rw [hl]; field_simp; ring
  have hXm : MeasurableSet (l⁻¹ • A) := hA.const_smul₀ _
  have hYm : MeasurableSet ((1 - l)⁻¹ • B) := hB.const_smul₀ _
  have hvolX : volume (l⁻¹ • A) = ENNReal.ofReal ((α + β) ^ d) := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, hVA,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (pow_nonneg (inv_pos.2 hl0).le _),
      ← hαd, hl, inv_pow_mul hα hβ]
  have hvolY : volume ((1 - l)⁻¹ • B) = ENNReal.ofReal ((α + β) ^ d) := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, hVB,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (pow_nonneg (inv_pos.2 (sub_pos.2 hl1)).le _),
      ← hβd, h1l, inv_pow_mul hβ hα, add_comm β α]
  have key := PrekopaLeindler.ennreal_vec d hl0 hl1
    (f := (l⁻¹ • A).indicator 1) (g := ((1 - l)⁻¹ • B).indicator 1) (k := (A + B).indicator 1)
    (measurable_one.indicator hXm) (measurable_one.indicator hYm) (measurable_one.indicator hABm)
    (fun x y => by
      by_cases hx : x ∈ l⁻¹ • A
      · by_cases hy : y ∈ (1 - l)⁻¹ • B
        · have hmem : l • x + (1 - l) • y ∈ A + B := by
            obtain ⟨a', ha', rfl⟩ := hx
            obtain ⟨b', hb', rfl⟩ := hy
            refine ⟨a', ha', b', hb', ?_⟩
            rw [smul_inv_smul₀ hl0.ne', smul_inv_smul₀ (sub_pos.2 hl1).ne']
          simp [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmem]
        · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (sub_pos.2 hl1)]
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hl0])
  rw [lintegral_indicator_one hXm, lintegral_indicator_one hYm, lintegral_indicator_one hABm,
    hvolX, hvolY, ← ENNReal.rpow_add _ _ (by simp; positivity) ENNReal.ofReal_ne_top] at key
  simp only [add_sub_cancel, ENNReal.rpow_one] at key
  have h2 : ENNReal.ofReal (α + β) ≤ volume (A + B) ^ ((1 : ℝ) / d) := by
    calc ENNReal.ofReal (α + β)
        = ENNReal.ofReal ((α + β) ^ d) ^ ((1 : ℝ) / d) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hc.le _) (by positivity), one_div,
            Real.pow_rpow_inv_natCast hc.le hdne]
      _ ≤ _ := ENNReal.rpow_le_rpow key (by positivity)
  rw [hVA, hVB, ENNReal.ofReal_rpow_of_nonneg hapos.le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hbpos.le (by positivity), ← ENNReal.ofReal_add hα.le hβ.le]
  exact h2


/-- The volume radius increases by at least the side length of the added open cube. -/
theorem volume_add_scaledCube_rpow_lowerBound {n : ℕ} (hn : 0 < n) {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤) (hEpos : volume E ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    volume E ^ ((1 : ℝ) / n) + ENNReal.ofReal r ≤
      volume (E + scaledCube n r 0) ^ ((1 : ℝ) / n) := by
  -- Take a Borel subset of full measure so that inclusion survives Minkowski addition.
  obtain ⟨K, hKE, hK, hKeq⟩ := hE.exists_measurable_subset_ae_eq
  have hKv : volume K = volume E := measure_congr hKeq
  let U := scaledCube n r (0 : Space n)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hUv : volume U = ENNReal.ofReal r ^ n := volume_scaledCube n r 0
  have h0 : volume U ≠ 0 := by rw [hUv]; positivity
  have hfin : volume U ≠ ∞ := volume_scaledCube_ne_top n r 0
  have hroot := brunnMinkowski_of_measurable_add hn hK hU.measurableSet
    (IsOpen.add_left (s := K) hU).measurableSet (hKv ▸ hEfin) hfin (hKv ▸ hEpos) h0
  rw [hKv, hUv, one_div, ENNReal.pow_rpow_inv_natCast hn.ne'] at hroot
  rw [one_div]
  exact hroot.trans (ENNReal.rpow_le_rpow
    (measure_mono (Set.add_subset_add hKE (Subset.rfl : U ⊆ U))) (by positivity))

/-- The volume-radius bound in real arithmetic when the expanded volume is finite. -/
theorem volume_add_scaledCube_real_rpow_lowerBound {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤)
    (hEpos : volume E ≠ 0) {r : ℝ} (hr : 0 < r)
    (hfin : volume (E + scaledCube n r 0) ≠ ⊤) :
    (volume E).toReal ^ ((1 : ℝ) / n) + r ≤
      (volume (E + scaledCube n r 0)).toReal ^ ((1 : ℝ) / n) := by
  have hroot := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
    (volume_add_scaledCube_rpow_lowerBound hn hE hEfin hEpos hr)
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEfin)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow] at hroot
  exact hroot

/-- Qualitative term in the concentration inequality for each Lebesgue representative. -/
theorem volume_add_scaledCube_lowerBound {n : ℕ} (hn : 0 < n) {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hu : volume E = 1) {r : ℝ} (hr : 0 < r) :
    (1 + ENNReal.ofReal r) ^ n ≤ volume (E + scaledCube n r 0) := by
  have hroot := volume_add_scaledCube_rpow_lowerBound hn hE (by simp [hu]) (by simp [hu]) hr
  rw [hu, ENNReal.one_rpow] at hroot
  have hpow := pow_le_pow_left' hroot n
  rwa [one_div, ENNReal.rpow_inv_natCast_pow hn.ne'] at hpow

end CubeWulffV2
