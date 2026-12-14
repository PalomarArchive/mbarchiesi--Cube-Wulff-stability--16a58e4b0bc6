module

public import CubeWulffV2.Products.Basics
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Measure

@[expose] public section

/-! The perimeter of the Wulff shape itself: `P_L(L) ≤ d |L|`.

Proof via the gauge `g` of `L`: for `ε ∈ (0,1)` the Lipschitz cutoff
`φ_ε = min 1 (max 0 ((1 - g)/ε))` is integrated by parts against `div X`
(`LipschitzWith.integral_lineDeriv_mul_eq` + Rademacher); sublinearity of the gauge
bounds `-Dφ_ε(x) (X x)` by `ε⁻¹ 1_{1-ε ≤ g < 1}`, and the layer `{1-ε ≤ g < 1}` has
volume `(1 - (1-ε)^d)|L| ≤ d ε |L|`. -/

namespace CubeWulffV2

open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise symmDiff Topology

variable {d : ℕ}

lemma IsWulffShape.mem_nhds_zero {L : Set (Block d)} (hL : IsWulffShape L) :
    L ∈ 𝓝 (0 : Block d) :=
  hL.isOpen.mem_nhds hL.zero_mem

lemma IsWulffShape.absorbent {L : Set (Block d)} (hL : IsWulffShape L) :
    Absorbent ℝ L :=
  absorbent_nhds_zero hL.mem_nhds_zero

lemma IsWulffShape.continuous_gauge {L : Set (Block d)} (hL : IsWulffShape L) :
    Continuous (gauge L) :=
  _root_.continuous_gauge hL.convex hL.mem_nhds_zero

lemma IsWulffShape.setOf_gauge_lt_one {L : Set (Block d)} (hL : IsWulffShape L) :
    {x : Block d | gauge L x < 1} = L :=
  setOfPred_gauge_lt_one_eq_self_of_isOpen hL.convex hL.zero_mem hL.isOpen

lemma IsWulffShape.setOf_gauge_lt_eq_smul {L : Set (Block d)} (hL : IsWulffShape L)
    {s : ℝ} (hs : 0 < s) :
    {x : Block d | gauge L x < s} = s • L := by
  ext x
  have h1 : gauge L x < s ↔ gauge L (s⁻¹ • x) < 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 hs.le), smul_eq_mul, inv_mul_lt_iff₀ hs, mul_one]
  have h2 : gauge L (s⁻¹ • x) < 1 ↔ s⁻¹ • x ∈ L := by
    have := Set.ext_iff.1 hL.setOf_gauge_lt_one (s⁻¹ • x)
    simpa using this
  rw [mem_ofPred_eq, h1, h2, ← mem_smul_set_iff_inv_smul_mem₀ hs.ne']

lemma IsWulffShape.volume_setOf_gauge_lt {L : Set (Block d)} (hL : IsWulffShape L)
    {s : ℝ} (hs : 0 < s) :
    volume {x : Block d | gauge L x < s} = ENNReal.ofReal (s ^ d) * volume L := by
  rw [hL.setOf_gauge_lt_eq_smul hs, Measure.addHaar_smul_of_nonneg volume hs.le,
    Module.finrank_fin_fun]

/-- The layer `{1 - ε ≤ g < 1}` of the gauge of `L`. -/
def gaugeLayer (L : Set (Block d)) (ε : ℝ) : Set (Block d) :=
  {x | gauge L x < 1} \ {x | gauge L x < 1 - ε}

lemma IsWulffShape.measurableSet_gaugeLayer {L : Set (Block d)} (hL : IsWulffShape L) (ε : ℝ) :
    MeasurableSet (gaugeLayer L ε) :=
  (isOpen_lt hL.continuous_gauge continuous_const).measurableSet.diff
    (isOpen_lt hL.continuous_gauge continuous_const).measurableSet

lemma IsWulffShape.toReal_volume_gaugeLayer {L : Set (Block d)} (hL : IsWulffShape L)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (volume (gaugeLayer L ε)).toReal = (1 - (1 - ε) ^ d) * (volume L).toReal := by
  have hs : 0 < 1 - ε := sub_pos.2 hε1
  have hsub : {x : Block d | gauge L x < 1 - ε} ⊆ {x : Block d | gauge L x < 1} :=
    fun x hx => lt_trans hx (sub_lt_self 1 hε0)
  have hm : MeasurableSet {x : Block d | gauge L x < 1 - ε} :=
    (isOpen_lt hL.continuous_gauge continuous_const).measurableSet
  have hle := measure_mono (μ := volume) hsub
  have hne : volume {x : Block d | gauge L x < 1} ≠ ∞ := by
    rw [hL.setOf_gauge_lt_one]; exact hL.volume_ne_top
  rw [gaugeLayer, measure_sdiff hsub hm.nullMeasurableSet (ne_top_of_le_ne_top hne hle),
    ENNReal.toReal_sub_of_le hle hne, hL.setOf_gauge_lt_one, hL.volume_setOf_gauge_lt hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le d)]
  ring

lemma IsWulffShape.volume_gaugeLayer_ne_top {L : Set (Block d)} (hL : IsWulffShape L) (ε : ℝ) :
    volume (gaugeLayer L ε) ≠ ∞ := by
  refine ne_top_of_le_ne_top hL.volume_ne_top (measure_mono ?_)
  intro x hx
  rw [← hL.setOf_gauge_lt_one]
  exact hx.1

/-- The cutoff profile `u ↦ min 1 (max 0 ((1 - u) / ε))`. -/
noncomputable def wulffCutoff (ε u : ℝ) : ℝ := min 1 (max 0 ((1 - u) / ε))

lemma wulffCutoff_eq_one {ε u : ℝ} (hε : 0 < ε) (h : u ≤ 1 - ε) : wulffCutoff ε u = 1 := by
  unfold wulffCutoff
  have : 1 ≤ (1 - u) / ε := by rw [le_div_iff₀ hε]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

lemma wulffCutoff_eq_zero {ε u : ℝ} (hε : 0 < ε) (h : 1 ≤ u) : wulffCutoff ε u = 0 := by
  unfold wulffCutoff
  have : (1 - u) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [max_eq_left this, min_eq_right zero_le_one]

lemma wulffCutoff_nonneg (ε u : ℝ) : 0 ≤ wulffCutoff ε u :=
  le_min zero_le_one (le_max_left _ _)

lemma wulffCutoff_le_one (ε u : ℝ) : wulffCutoff ε u ≤ 1 :=
  min_le_left _ _

lemma clamp_sub_le_abs (y y' : ℝ) :
    min 1 (max 0 y) - min 1 (max 0 y') ≤ |y - y'| := by
  have h1 := le_abs_self (y - y')
  have h2 := neg_abs_le (y - y')
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma wulffCutoff_sub_le {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    wulffCutoff ε a - wulffCutoff ε b ≤ ε⁻¹ * |a - b| := by
  unfold wulffCutoff
  refine (clamp_sub_le_abs _ _).trans (le_of_eq ?_)
  rw [← sub_div, abs_div, abs_of_pos hε, div_eq_inv_mul, ← abs_neg]
  ring_nf

lemma wulffCutoff_antitone {ε : ℝ} (hε : 0 < ε) : Antitone (wulffCutoff ε) := by
  intro a b hab
  unfold wulffCutoff
  apply min_le_min_left
  apply max_le_max_left
  exact div_le_div_of_nonneg_right (by linarith) hε.le

lemma wulffCutoff_lipschitzWith {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (wulffCutoff ε) := by
  refine LipschitzWith.of_le_add_mul _ fun a b => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hε.le), Real.dist_eq]
  linarith [wulffCutoff_sub_le hε a b]

lemma IsWulffShape.exists_lipschitzWith_cutoff {L : Set (Block d)} (hL : IsWulffShape L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, LipschitzWith C (fun x => wulffCutoff ε (gauge L x)) := by
  obtain ⟨K, hK⟩ := hL.convex.lipschitz_gauge hL.mem_nhds_zero
  exact ⟨_, (wulffCutoff_lipschitzWith hε).comp hK⟩

/-- Key pointwise bound: at a differentiability point of `φ_ε = wulffCutoff ε ∘ gauge L`,
`-Dφ_ε(x) v ≤ ε⁻¹ 1_{layer}(x)` for every `v` with `gauge L v ≤ 1`. -/
lemma IsWulffShape.neg_fderiv_cutoff_le {L : Set (Block d)} (hL : IsWulffShape L)
    {ε : ℝ} (hε : 0 < ε) {x v : Block d}
    (hx : DifferentiableAt ℝ (fun y => wulffCutoff ε (gauge L y)) x) (hv : gauge L v ≤ 1) :
    -(fderiv ℝ (fun y => wulffCutoff ε (gauge L y)) x v) ≤
      (gaugeLayer L ε).indicator (fun _ => ε⁻¹) x := by
  set φ : Block d → ℝ := fun y => wulffCutoff ε (gauge L y) with hφdef
  have hT : Tendsto (fun t : ℝ => t⁻¹ • (φ (x + t • v) - φ x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ φ x v)) :=
    (hx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hT' : Tendsto (fun t : ℝ => t⁻¹ * (φ x - φ (x + t • v))) (𝓝[>] 0)
      (𝓝 (-(fderiv ℝ φ x v))) := by
    convert hT.neg using 2 with t
    rw [smul_eq_mul]
    ring
  apply le_of_tendsto hT'
  have hg : ∀ t : ℝ, 0 ≤ t → gauge L (x + t • v) ≤ gauge L x + t := fun t ht => by
    refine (gauge_add_le hL.convex hL.absorbent x (t • v)).trans ?_
    rw [gauge_smul_of_nonneg ht, smul_eq_mul]
    nlinarith
  have hφ : ∀ t : ℝ, 0 ≤ t →
      φ x - φ (x + t • v) ≤ wulffCutoff ε (gauge L x) - wulffCutoff ε (gauge L x + t) :=
    fun t ht => by
      have := wulffCutoff_antitone hε (hg t ht)
      simp only [φ]
      linarith
  by_cases hS : x ∈ gaugeLayer L ε
  · rw [indicator_of_mem hS]
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 := (hφ t ht.le).trans (wulffCutoff_sub_le hε _ _)
    have h2 : |gauge L x - (gauge L x + t)| = t := by
      rw [sub_add_cancel_left, abs_neg, abs_of_pos ht]
    rw [h2] at h1
    calc t⁻¹ * (φ x - φ (x + t • v)) ≤ t⁻¹ * (ε⁻¹ * t) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
      _ = ε⁻¹ := by field_simp
  · rw [indicator_of_notMem hS]
    have hS' : gauge L x < 1 → gauge L x < 1 - ε := fun h => by
      by_contra h'
      exact hS ⟨h, h'⟩
    rcases lt_or_ge (gauge L x) 1 with h1 | h1
    · have h2 := hS' h1
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h2)] with t ht
      have h3 := hφ t ht.1.le
      rw [wulffCutoff_eq_one hε h2.le, wulffCutoff_eq_one hε (by linarith [ht.2])] at h3
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (by linarith)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h3 := hφ t ht.le
      rw [wulffCutoff_eq_zero hε h1, wulffCutoff_eq_zero hε (by linarith)] at h3
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le) (by linarith)

/-- Integration by parts of `φ div X` for a Lipschitz `φ` and a `C¹` compactly supported `X`. -/
lemma integral_mul_divergence_eq {φ : Block d → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ)
    {X : Block d → Block d} (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) :
    ∫ x, φ x * divergence X x = ∫ x, -(fderiv ℝ φ x (X x)) := by
  have hXd : Differentiable ℝ X := hX.differentiable one_ne_zero
  have hcd : ∀ k : Fin d, ContDiff ℝ 1 (fun x => X x k) := fun k => contDiff_pi.1 hX k
  have hcc : ∀ k : Fin d, HasCompactSupport (fun x => X x k) := fun k =>
    hXc.comp_left (g := fun v : Block d => v k) rfl
  have hfd : ∀ (k : Fin d) (x w : Block d),
      fderiv ℝ (fun y => X y k) x w = fderiv ℝ X x w k := fun k x w => by
    rw [(hasFDerivAt_pi'.1 (hXd x).hasFDerivAt k).fderiv]
    rfl
  have hcont : ∀ k : Fin d, Continuous (fun x => fderiv ℝ X x (Pi.single k 1) k) := fun k =>
    (continuous_apply k).comp ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcs : ∀ k : Fin d, HasCompactSupport (fun x => fderiv ℝ X x (Pi.single k 1) k) :=
    fun k => (hXc.fderiv ℝ).comp_left
      (g := fun A : Block d →L[ℝ] Block d => A (Pi.single k 1) k) (by simp)
  have hk : ∀ k : Fin d, ∫ x, φ x * fderiv ℝ X x (Pi.single k 1) k =
      -∫ x, lineDeriv ℝ φ x (Pi.single k 1) * X x k := by
    intro k
    obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hcc k) (hcd k) one_ne_zero
    rw [hφ.integral_lineDeriv_mul_eq (μ := volume) hD (hcc k) (Pi.single k 1), ← integral_neg]
    congr 1
    ext x
    rw [((hcd k).differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg, hfd]
    ring
  have hint1 : ∀ k : Fin d, Integrable (fun x => φ x * fderiv ℝ X x (Pi.single k 1) k) :=
    fun k => (hφ.continuous.mul (hcont k)).integrable_of_hasCompactSupport (hcs k).mul_left
  have hint2 : ∀ k : Fin d,
      Integrable (fun x => lineDeriv ℝ φ x (Pi.single k 1) * X x k) := fun k =>
    ((hcd k).continuous.integrable_of_hasCompactSupport (hcc k)).bdd_mul
      (aestronglyMeasurable_lineDeriv hφ.continuous _)
      (.of_forall fun _ => norm_lineDeriv_le_of_lipschitz ℝ hφ)
  calc ∫ x, φ x * divergence X x = ∑ k, ∫ x, φ x * fderiv ℝ X x (Pi.single k 1) k := by
        rw [← integral_finsetSum _ fun k _ => hint1 k]
        congr 1
        ext x
        rw [divergence_block, Finset.mul_sum]
    _ = -∫ x, ∑ k, lineDeriv ℝ φ x (Pi.single k 1) * X x k := by
        rw [integral_finsetSum _ fun k _ => hint2 k, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => hk k
    _ = ∫ x, -(fderiv ℝ φ x (X x)) := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hφ.ae_differentiableAt (μ := volume)] with x hx
        congr 1
        conv_rhs => rw [← Finset.univ_sum_single (X x)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hs : (Pi.single k (X x k) : Block d) =
            X x k • (Pi.single k (1 : ℝ) : Block d) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [hx.lineDeriv_eq_fderiv, hs, map_smul, smul_eq_mul, mul_comm]

lemma IsWulffShape.setIntegral_divergence_le {L : Set (Block d)} (hL : IsWulffShape L)
    {X : Block d → Block d} (hX : IsTestField L X) :
    ∫ x in L, divergence X x ≤ d * (volume L).toReal := by
  obtain ⟨M, hM⟩ := (continuous_divergence hX.contDiff).bounded_above_of_compact_support
    (hasCompactSupport_divergence hX.hasCompactSupport)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set V := (volume L).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hdiv := integrable_divergence hX.contDiff hX.hasCompactSupport
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ x in L, divergence X x ≤ d * V + (M * d * V) * ε := by
    intro ε hε0 hε1
    set φ : Block d → ℝ := fun y => wulffCutoff ε (gauge L y) with hφdef
    obtain ⟨C, hC⟩ := hL.exists_lipschitzWith_cutoff hε0
    set S := gaugeLayer L ε with hSdef
    have hSm : MeasurableSet S := hL.measurableSet_gaugeLayer ε
    have hSfin : volume S ≠ ∞ := hL.volume_gaugeLayer_ne_top ε
    have hSvol : (volume S).toReal = (1 - (1 - ε) ^ d) * V :=
      hL.toReal_volume_gaugeLayer hε0 hε1
    have hint_ind : ∀ c : ℝ, Integrable (S.indicator fun _ => c) :=
      fun c => (integrable_indicator_iff hSm).2 (integrableOn_const hSfin)
    have hint_φ : Integrable (fun x => φ x * divergence X x) :=
      hdiv.bdd_mul hC.continuous.aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (wulffCutoff_nonneg _ _)]
        exact wulffCutoff_le_one _ _)
    have hpt : ∀ x, L.indicator (divergence X) x ≤
        φ x * divergence X x + S.indicator (fun _ => M) x := by
      intro x
      have hMx : |divergence X x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
      have hind0 : 0 ≤ S.indicator (fun _ => M) x := indicator_nonneg (fun _ _ => hM0) x
      by_cases hxL : x ∈ L
      · rw [indicator_of_mem hxL]
        have hg1 : gauge L x < 1 := by
          rw [← hL.setOf_gauge_lt_one] at hxL
          exact hxL
        by_cases hxS : x ∈ S
        · rw [indicator_of_mem hxS]
          have h0 := wulffCutoff_nonneg ε (gauge L x)
          have h1 := wulffCutoff_le_one ε (gauge L x)
          have h2 := abs_le.1 hMx
          simp only [φ]
          nlinarith
        · have hlt : gauge L x < 1 - ε := by
            by_contra h
            exact hxS ⟨hg1, h⟩
          simp only [φ]
          rw [wulffCutoff_eq_one hε0 hlt.le]
          linarith
      · rw [indicator_of_notMem hxL]
        have hg1 : 1 ≤ gauge L x := by
          rw [← hL.setOf_gauge_lt_one] at hxL
          simpa using hxL
        simp only [φ]
        rw [wulffCutoff_eq_zero hε0 hg1]
        linarith
    have hneg : ∫ x, -(fderiv ℝ φ x (X x)) ≤ ∫ x, S.indicator (fun _ => ε⁻¹) x := by
      by_cases hi : Integrable (fun x => -(fderiv ℝ φ x (X x)))
      · refine integral_mono_ae hi (hint_ind _) ?_
        filter_upwards [hC.ae_differentiableAt (μ := volume)] with x hx
        refine hL.neg_fderiv_cutoff_le hε0 hx ?_
        exact (gauge_le_one_iff_mem_closure hL.convex hL.mem_nhds_zero).2 (hX.mem_closure x)
      · rw [integral_undef hi]
        exact integral_nonneg fun x => indicator_nonneg (fun _ _ => (inv_pos.2 hε0).le) x
    have h1 : ∫ x in L, divergence X x ≤
        (volume S).toReal * ε⁻¹ + (volume S).toReal * M := by
      rw [← integral_indicator hL.measurableSet]
      calc ∫ x, L.indicator (divergence X) x
          ≤ ∫ x, (φ x * divergence X x + S.indicator (fun _ => M) x) :=
            integral_mono (hdiv.indicator hL.measurableSet) (hint_φ.add (hint_ind M)) hpt
        _ = (∫ x, -(fderiv ℝ φ x (X x))) + ∫ x, S.indicator (fun _ => M) x := by
            rw [integral_add hint_φ (hint_ind M),
              integral_mul_divergence_eq hC hX.contDiff hX.hasCompactSupport]
        _ ≤ (∫ x, S.indicator (fun _ => ε⁻¹) x) + ∫ x, S.indicator (fun _ => M) x := by
            gcongr
        _ = _ := by
            simp only [integral_indicator_const _ hSm, smul_eq_mul, measureReal_def]
    rw [hSvol] at h1
    have hb1 : 1 - (1 - ε) ^ d ≤ d * ε := by
      have := one_add_mul_le_pow (a := -ε) (by linarith) d
      rw [← sub_eq_add_neg] at this
      linarith
    have h3 : (1 - (1 - ε) ^ d) * ε⁻¹ ≤ d := by
      rw [← div_eq_mul_inv, div_le_iff₀ hε0]
      exact hb1
    nlinarith [mul_le_mul_of_nonneg_right h3 hV0,
      mul_le_mul_of_nonneg_right hb1 (mul_nonneg hV0 hM0)]
  have hT : Tendsto (fun ε : ℝ => d * V + (M * d * V) * ε) (𝓝[>] 0) (𝓝 (d * V)) := by
    have : Tendsto (fun ε : ℝ => d * V + (M * d * V) * ε) (𝓝 0)
        (𝓝 (d * V + (M * d * V) * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact key ε hε.1 hε.2

set_option linter.unusedVariables false in
theorem anisoPerimeter_self_le (hd : 1 ≤ d) {L : Set (Block d)} (hL : IsWulffShape L) :
    anisoPerimeter L L ≤ ENNReal.ofReal d * volume L := by
  refine iSup₂_le fun X hX => ?_
  rw [← ENNReal.ofReal_toReal hL.volume_ne_top, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  exact ENNReal.ofReal_le_ofReal (hL.setIntegral_divergence_le hX)

end CubeWulffV2
