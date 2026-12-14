module

public import CubeWulffV2.Products.Basics
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! The case `d = 1` of the quantitative Wulff inequality, with constant `C_0(1) = 2`:
a set of finite perimeter on the line is a finite union of intervals.

Proof: transport to `ℝ` along `Fin 1 → ℝ ≃ ℝ`. Test fields are telescoping sums of
smooth steps `t ↦ smoothTransition ((t - p) / (2 r) + 1 / 2)` times constant vectors in
`closure L`; their divergences are kernels of mass one concentrating at the points `p`,
and the Lebesgue differentiation theorem (at Lebesgue points of the indicator) gives
`P_L(F) ≥ 1`, and `P_L(F) ≥ 2` unless `F` is a.e. an interval. -/

namespace CubeWulffV2.OneDim

open MeasureTheory Set Filter Topology Metric

theorem sum_castSucc_sub_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.castSucc - f k.succ) = f 0 - f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => f i.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at this ⊢
    rw [this, Fin.succ_last]
    ring

theorem deriv_smoothTransition_eq_zero {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition s = 0 := by
  rcases not_and_or.1 hs with h | h
  · push Not at h
    have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
    rw [this.deriv_eq, deriv_const]
  · push Not at h
    have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
    rw [this.deriv_eq, deriv_const]

theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, ∀ s, |deriv Real.smoothTransition s| ≤ M := by
  obtain ⟨M, hM⟩ := continuous_deriv_smoothTransition.bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun s hs => deriv_smoothTransition_eq_zero hs)
  exact ⟨M, fun s => by simpa using hM s⟩

/-- The smooth step from `0` to `1` on `[p - r, p + r]`. -/
noncomputable def step (r p t : ℝ) : ℝ := Real.smoothTransition ((t - p) / (2 * r) + 1 / 2)

/-- Its derivative, a kernel supported in `[p - r, p + r]` with integral `1`. -/
noncomputable def kernel (r p t : ℝ) : ℝ :=
  deriv Real.smoothTransition ((t - p) / (2 * r) + 1 / 2) / (2 * r)

theorem hasDerivAt_step (r p t : ℝ) : HasDerivAt (step r p) (kernel r p t) t := by
  have hin : HasDerivAt (fun t : ℝ => (t - p) / (2 * r) + 1 / 2) (1 / (2 * r)) t := by
    simpa using (((hasDerivAt_id t).sub_const p).div_const (2 * r)).add_const (1 / 2)
  have hH : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - p) / (2 * r) + 1 / 2)) ((t - p) / (2 * r) + 1 / 2) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.differentiableAt
      |>.hasDerivAt
  have := hH.comp t hin
  rw [kernel, div_eq_mul_one_div]
  exact this

theorem contDiff_step (r p : ℝ) : ContDiff ℝ 1 (step r p) := by
  unfold step
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const)

theorem step_nonneg (r p t : ℝ) : 0 ≤ step r p t := Real.smoothTransition.nonneg _

theorem step_le_one (r p t : ℝ) : step r p t ≤ 1 := Real.smoothTransition.le_one _

theorem step_eq_zero {r p t : ℝ} (hr : 0 < r) (ht : t ≤ p - r) : step r p t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : (t - p) / (2 * r) ≤ -1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem step_eq_one {r p t : ℝ} (hr : 0 < r) (ht : p + r ≤ t) : step r p t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 1 / 2 ≤ (t - p) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

theorem step_anti {r p q : ℝ} (hr : 0 < r) (hpq : p ≤ q) (t : ℝ) : step r q t ≤ step r p t := by
  apply Real.smoothTransition.monotone
  have : (t - q) / (2 * r) ≤ (t - p) / (2 * r) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem continuous_kernel (r p : ℝ) : Continuous (kernel r p) := by
  unfold kernel
  exact (continuous_deriv_smoothTransition.comp
    (((continuous_id.sub continuous_const).div_const _).add continuous_const)).div_const _

theorem kernel_eq_zero {r p t : ℝ} (hr : 0 < r) (ht : t ∉ closedBall p r) : kernel r p t = 0 := by
  unfold kernel
  rw [deriv_smoothTransition_eq_zero, zero_div]
  intro h
  apply ht
  rw [mem_closedBall, Real.dist_eq]
  have e : t - p = 2 * r * ((t - p) / (2 * r)) := by field_simp
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

theorem support_kernel_subset {r p : ℝ} (hr : 0 < r) :
    Function.support (kernel r p) ⊆ closedBall p r := by
  intro t ht
  by_contra h
  exact ht (kernel_eq_zero hr h)

theorem hasCompactSupport_kernel {r p : ℝ} (hr : 0 < r) : HasCompactSupport (kernel r p) :=
  HasCompactSupport.intro (isCompact_closedBall p r) fun _ ht => kernel_eq_zero hr ht

theorem integrable_kernel {r p : ℝ} (hr : 0 < r) : Integrable (kernel r p) :=
  (continuous_kernel r p).integrable_of_hasCompactSupport (hasCompactSupport_kernel hr)

theorem integral_kernel {r p : ℝ} (hr : 0 < r) : ∫ t, kernel r p t = 1 := by
  have h := integral_of_hasDerivAt_of_tendsto (fun t => hasDerivAt_step r p t)
    (integrable_kernel hr) (m := 0) (n := 1) ?_ ?_
  · rw [h]; ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (p - r)] with t ht
    exact (step_eq_zero hr ht).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (p + r)] with t ht
    exact (step_eq_one hr ht).symm

theorem abs_kernel_le {M : ℝ} (hM : ∀ s, |deriv Real.smoothTransition s| ≤ M) {r : ℝ}
    (hr : 0 < r) (p t : ℝ) : |kernel r p t| ≤ M / (2 * r) := by
  unfold kernel
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
  exact div_le_div_of_nonneg_right (hM _) (by positivity)

/-- `x` is a Lebesgue point of the indicator of `S`, with value `c`. -/
def LebPt (S : Set ℝ) (x c : ℝ) : Prop :=
  Tendsto (fun r => ⨍ y in closedBall x r, ‖S.indicator (1 : ℝ → ℝ) y - c‖) (𝓝[>] 0) (𝓝 0)

theorem ae_lebPt {S : Set ℝ} (hS : MeasurableSet S) : ∀ᵐ x, LebPt S x (S.indicator 1 x) := by
  have hloc : LocallyIntegrable (S.indicator (1 : ℝ → ℝ)) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hS
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hloc 1] with x hx
  refine hx (fun _ => x) (fun r => r) tendsto_id ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp [hr.le]

theorem tendsto_setIntegral_kernel {S : Set ℝ} (hS : MeasurableSet S) {x c : ℝ}
    (h : LebPt S x c) : Tendsto (fun r => ∫ t in S, kernel r x t) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨M, hM⟩ := exists_bound_deriv_smoothTransition
  have key := tendsto_integral_smul_of_tendsto_average_norm_sub (μ := volume)
    (a := fun r => closedBall x r) (g := fun r => kernel r x) (f := S.indicator 1) M h ?_ ?_ ?_ ?_
  · refine key.congr' ?_
    filter_upwards with r
    rw [← integral_indicator hS]
    congr 1
    ext t
    by_cases ht : t ∈ S <;> simp [ht]
  · filter_upwards with r
    exact (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).indicator hS
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (integral_kernel hr).symm
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact support_kernel_subset hr
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    intro t
    rw [Real.volume_real_closedBall hr.le]
    exact abs_kernel_le hM hr x t


open scoped ENNReal Pointwise symmDiff

/-- The line `ℝ` inside `Block 1`, and the section of a set of `Block 1`. -/
def sec (F : Set (Block 1)) : Set ℝ := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' F

theorem mem_sec {F : Set (Block 1)} {t : ℝ} : t ∈ sec F ↔ (fun _ : Fin 1 => t) ∈ F := Iff.rfl

theorem measurableSet_sec {F : Set (Block 1)} (hF : MeasurableSet F) : MeasurableSet (sec F) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable hF

theorem volume_sec (F : Set (Block 1)) : volume (sec F) = volume F :=
  ((volume_preserving_funUnique (Fin 1) ℝ).symm _).measure_preimage_equiv F

theorem setIntegral_comp_eval (g : ℝ → ℝ) (F : Set (Block 1)) :
    ∫ x in F, g (x 0) = ∫ t in sec F, g t := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g (sec F)
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' sec F = F := by
    ext x
    simp only [sec, mem_preimage, MeasurableEquiv.symm_apply_apply]
  rw [hpre] at h
  exact h

theorem divergence_comp_eval {G : ℝ → Block 1} {x : Block 1} (hG : DifferentiableAt ℝ G (x 0)) :
    divergence (fun y : Block 1 => G (y 0)) x = deriv G (x 0) 0 := by
  rw [divergence_block, Fin.sum_univ_one]
  have h1 : HasFDerivAt (fun y : Block 1 => y 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
    hasFDerivAt_apply 0 x
  have h2 : HasFDerivAt (fun y : Block 1 => G (y 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv G (x 0))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) x :=
    hG.hasDerivAt.hasFDerivAt.comp x h1
  rw [h2.fderiv]
  simp

theorem convex_sum_mem {S : Set (Block 1)} (hS : Convex ℝ S) (h0 : (0 : Block 1) ∈ S) {n : ℕ}
    (w : Fin n → ℝ) (v : Fin n → Block 1) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k ≤ 1)
    (hv : ∀ k, v k ∈ S) : ∑ k, w k • v k ∈ S := by
  by_cases hs : ∑ k, w k = 0
  · have : ∀ k, w k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw k)).1 hs k (Finset.mem_univ k)
    simpa [this] using h0
  · have hpos : 0 < ∑ k, w k := lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hw k) (Ne.symm hs)
    have hin : ∑ k, (w k / ∑ j, w j) • v k ∈ S := by
      refine hS.sum_mem (fun k _ => div_nonneg (hw k) hpos.le) ?_ (fun k _ => hv k)
      rw [← Finset.sum_div, div_self hs]
    have := hS.smul_mem_of_zero_mem h0 hin ⟨hpos.le, hw1⟩
    convert this using 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_div_cancel₀ _ hs]

/-- The profile of the test fields. -/
noncomputable def profile (r : ℝ) {n : ℕ} (p : Fin (n + 1) → ℝ) (v : Fin n → Block 1) (t : ℝ) :
    Block 1 :=
  ∑ k, (step r (p k.castSucc) t - step r (p k.succ) t) • v k

theorem hasDerivAt_profile (r : ℝ) {n : ℕ} (p : Fin (n + 1) → ℝ) (v : Fin n → Block 1) (t : ℝ) :
    HasDerivAt (profile r p v)
      (∑ k, (kernel r (p k.castSucc) t - kernel r (p k.succ) t) • v k) t := by
  unfold profile
  have := HasDerivAt.sum (u := Finset.univ) (x := t)
    (A := fun k t => (step r (p k.castSucc) t - step r (p k.succ) t) • v k)
    (A' := fun k => (kernel r (p k.castSucc) t - kernel r (p k.succ) t) • v k)
    (fun k _ => ((hasDerivAt_step r _ t).sub (hasDerivAt_step r _ t)).smul_const (v k))
  convert this using 1
  ext t
  simp

theorem contDiff_profile (r : ℝ) {n : ℕ} (p : Fin (n + 1) → ℝ) (v : Fin n → Block 1) :
    ContDiff ℝ 1 (profile r p v) := by
  unfold profile
  exact ContDiff.sum fun k _ => ((contDiff_step r _).sub (contDiff_step r _)).smul contDiff_const

theorem divergence_profile (r : ℝ) {n : ℕ} (p : Fin (n + 1) → ℝ) (v : Fin n → Block 1)
    (x : Block 1) :
    divergence (fun y : Block 1 => profile r p v (y 0)) x =
      ∑ k, (kernel r (p k.castSucc) (x 0) - kernel r (p k.succ) (x 0)) * v k 0 := by
  rw [divergence_comp_eval (hasDerivAt_profile r p v (x 0)).differentiableAt,
    (hasDerivAt_profile r p v (x 0)).deriv]
  simp

theorem isTestField_profile {L : Set (Block 1)} (hL : IsWulffShape L) {r : ℝ} (hr : 0 < r)
    {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : Monotone p) {v : Fin n → Block 1}
    (hv : ∀ k, v k ∈ closure L) :
    IsTestField L (fun y : Block 1 => profile r p v (y 0)) := by
  refine ⟨(contDiff_profile r p v).comp (contDiff_apply ℝ ℝ 0), ?_, fun y => ?_⟩
  · refine HasCompactSupport.intro (K := Set.pi univ fun _ => Icc (p 0 - r) (p (Fin.last n) + r))
      (isCompact_univ_pi fun _ => isCompact_Icc) fun y hy => ?_
    have hy0 : y 0 ∉ Icc (p 0 - r) (p (Fin.last n) + r) := by
      intro h
      apply hy
      intro i _
      rw [Subsingleton.elim i 0]
      exact h
    unfold profile
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases not_and_or.1 hy0 with h | h
    · push Not at h
      rw [step_eq_zero hr (by linarith [hp (Fin.zero_le k.castSucc)]),
        step_eq_zero hr (by linarith [hp (Fin.zero_le k.succ)])]
      simp
    · push Not at h
      rw [step_eq_one hr (by linarith [hp (Fin.le_last k.castSucc)]),
        step_eq_one hr (by linarith [hp (Fin.le_last k.succ)])]
      simp
  · refine convex_sum_mem hL.convex_closure hL.zero_mem_closure _ v (fun k => ?_) ?_ hv
    · exact sub_nonneg.2 (step_anti hr (hp (Fin.castSucc_le_succ k)) _)
    · rw [sum_castSucc_sub_succ (fun j => step r (p j) (y 0))]
      linarith [step_le_one r (p 0) (y 0), step_nonneg r (p (Fin.last n)) (y 0)]


theorem setIntegral_divergence_profile (F : Set (Block 1)) {r : ℝ} (hr : 0 < r) {n : ℕ}
    (p : Fin (n + 1) → ℝ) (v : Fin n → Block 1) :
    ∫ x in F, divergence (fun y : Block 1 => profile r p v (y 0)) x =
      ∑ k, v k 0 * ((∫ t in sec F, kernel r (p k.castSucc) t) -
        ∫ t in sec F, kernel r (p k.succ) t) := by
  simp_rw [divergence_profile]
  have h := setIntegral_comp_eval
    (fun t => ∑ k, (kernel r (p k.castSucc) t - kernel r (p k.succ) t) * v k 0) F
  rw [h, integral_finsetSum Finset.univ
    (f := fun k t => (kernel r (p k.castSucc) t - kernel r (p k.succ) t) * v k 0) (fun k _ =>
    (((integrable_kernel hr).sub (integrable_kernel hr)).mul_const _).integrableOn)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_sub (integrable_kernel hr).integrableOn
    (integrable_kernel hr).integrableOn, mul_comm]

theorem le_anisoPerimeter_of_lebPt {L F : Set (Block 1)} (hL : IsWulffShape L)
    (hF : MeasurableSet F) {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : Monotone p)
    {v : Fin n → Block 1} (hv : ∀ k, v k ∈ closure L) {c : Fin (n + 1) → ℝ}
    (hc : ∀ j, LebPt (sec F) (p j) (c j)) :
    ENNReal.ofReal (∑ k, v k 0 * (c k.castSucc - c k.succ)) ≤ anisoPerimeter L F := by
  have lim : Tendsto (fun r => ∑ k, v k 0 * ((∫ t in sec F, kernel r (p k.castSucc) t) -
      ∫ t in sec F, kernel r (p k.succ) t)) (𝓝[>] 0)
      (𝓝 (∑ k, v k 0 * (c k.castSucc - c k.succ))) :=
    tendsto_finsetSum _ fun k _ =>
      ((tendsto_setIntegral_kernel (measurableSet_sec hF) (hc _)).sub
        (tendsto_setIntegral_kernel (measurableSet_sec hF) (hc _))).const_mul _
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp lim) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply]
  rw [← setIntegral_divergence_profile F hr p v]
  exact le_anisoPerimeter (isTestField_profile hL hr hp hv)

theorem wulff_interval {L : Set (Block 1)} (hL : IsWulffShape L) (hL1 : volume L = 1) :
    ∃ a b : ℝ, b - a = 1 ∧ (fun _ : Fin 1 => a) ∈ closure L ∧ (fun _ : Fin 1 => b) ∈ closure L ∧
      Ioo a b ⊆ sec L ∧ sec L ⊆ Icc a b := by
  have hne : (sec L).Nonempty := ⟨0, by rw [mem_sec]; exact hL.zero_mem⟩
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  have hbdd : ∀ t ∈ sec L, |t| ≤ R := fun t ht => by
    have := hR ht
    change (fun _ : Fin 1 => t) ∈ closedBall (0 : Block 1) R at this
    rw [mem_closedBall, dist_zero_right, pi_norm_const] at this
    simpa using this
  have hbb : BddBelow (sec L) := ⟨-R, fun t ht => by linarith [(abs_le.1 (hbdd t ht)).1]⟩
  have hba : BddAbove (sec L) := ⟨R, fun t ht => (abs_le.1 (hbdd t ht)).2⟩
  have hconv : Convex ℝ (sec L) := by
    intro s hs t ht α β hα hβ hαβ
    rw [mem_sec]
    have := hL.convex hs ht hα hβ hαβ
    convert this using 1
    ext
    simp
  have hIoo : Ioo (sInf (sec L)) (sSup (sec L)) ⊆ sec L := fun y hy => by
    obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne hy.1
    obtain ⟨t, ht, hyt⟩ := exists_lt_of_lt_csSup hne hy.2
    exact hconv.ordConnected.out hs ht ⟨hsy.le, hyt.le⟩
  have hIcc : sec L ⊆ Icc (sInf (sec L)) (sSup (sec L)) := fun t ht =>
    ⟨csInf_le hbb ht, le_csSup hba ht⟩
  have hc : Continuous fun t : ℝ => (fun _ : Fin 1 => t) := continuous_pi fun _ => continuous_id
  refine ⟨sInf (sec L), sSup (sec L), ?_, map_mem_closure hc (csInf_mem_closure hne hbb)
    (fun t ht => ht), map_mem_closure hc (csSup_mem_closure hne hba) (fun t ht => ht), hIoo, hIcc⟩
  have h1 : volume (Ioo (sInf (sec L)) (sSup (sec L))) ≤ 1 := by
    rw [← hL1, ← volume_sec L]; exact measure_mono hIoo
  have h2 : 1 ≤ volume (Icc (sInf (sec L)) (sSup (sec L))) := by
    rw [← hL1, ← volume_sec L]; exact measure_mono hIcc
  rw [Real.volume_Ioo] at h1
  rw [Real.volume_Icc] at h2
  exact ENNReal.ofReal_eq_one.1 (le_antisymm h1 h2)

theorem exists_mem_of_ae {s : Set ℝ} {P : ℝ → Prop} (hs : volume s ≠ 0)
    (h : ∀ᵐ x, x ∈ s → P x) : ∃ x ∈ s, P x := by
  by_contra hne
  push Not at hne
  apply hs
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
  simp only [mem_ofPred_eq, not_imp]
  exact ⟨hx, hne x hx⟩

theorem ae_lebPt_cases {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ x, (x ∈ S → LebPt S x 1) ∧ (x ∉ S → LebPt S x 0) := by
  filter_upwards [ae_lebPt hS] with x hx
  constructor <;> intro h <;> simpa [h] using hx

theorem volume_le_of_diff_null {s S : Set ℝ} (h : volume (s \ S) = 0) : volume s ≤ volume S := by
  calc volume s ≤ volume ((s \ S) ∪ S) := measure_mono fun y hy => by
          by_cases hyS : y ∈ S
          · exact Or.inr hyS
          · exact Or.inl ⟨hy, hyS⟩
    _ ≤ volume (s \ S) + volume S := measure_union_le _ _
    _ = volume S := by rw [h, zero_add]

theorem exists_lt_lebPt_zero {S : Set ℝ} (hS : MeasurableSet S) (hSt : volume S ≠ ∞) (x₁ : ℝ) :
    ∃ x₀ < x₁, LebPt S x₀ 0 := by
  have h : volume (Iio x₁ \ S) ≠ 0 := by
    intro h0
    have := volume_le_of_diff_null h0
    rw [Real.volume_Iio] at this
    exact hSt (top_le_iff.1 this)
  obtain ⟨x, hx, hP⟩ := exists_mem_of_ae h (by
    filter_upwards [ae_lebPt_cases hS] with x hx h
    exact hx.2 h.2)
  exact ⟨x, hx.1, hP⟩

theorem exists_gt_lebPt_zero {S : Set ℝ} (hS : MeasurableSet S) (hSt : volume S ≠ ∞) (x₁ : ℝ) :
    ∃ x₀, x₁ < x₀ ∧ LebPt S x₀ 0 := by
  have h : volume (Ioi x₁ \ S) ≠ 0 := by
    intro h0
    have := volume_le_of_diff_null h0
    rw [Real.volume_Ioi] at this
    exact hSt (top_le_iff.1 this)
  obtain ⟨x, hx, hP⟩ := exists_mem_of_ae h (by
    filter_upwards [ae_lebPt_cases hS] with x hx h
    exact hx.2 h.2)
  exact ⟨x, hx.1, hP⟩

theorem exists_lebPt_one {S : Set ℝ} (hS : MeasurableSet S) (hS0 : volume S ≠ 0) :
    ∃ x, LebPt S x 1 := by
  obtain ⟨x, -, hx⟩ := exists_mem_of_ae hS0 (by
    filter_upwards [ae_lebPt_cases hS] with x hx h
    exact hx.1 h)
  exact ⟨x, hx⟩

/-- Fact (i): `P_L(F) ≥ 1`. -/
theorem one_le_anisoPerimeter {L F : Set (Block 1)} (hL : IsWulffShape L) (hL1 : volume L = 1)
    (hF : MeasurableSet F) (hF0 : volume F ≠ 0) (hFt : volume F ≠ ∞) :
    1 ≤ anisoPerimeter L F := by
  obtain ⟨a, b, hab, ha, hb, -, -⟩ := wulff_interval hL hL1
  have hS := measurableSet_sec hF
  have hS0 : volume (sec F) ≠ 0 := by rwa [volume_sec]
  have hSt : volume (sec F) ≠ ∞ := by rwa [volume_sec]
  obtain ⟨x₁, hx₁⟩ := exists_lebPt_one hS hS0
  obtain ⟨x₀, h01, hx₀⟩ := exists_lt_lebPt_zero hS hSt x₁
  obtain ⟨x₂, h12, hx₂⟩ := exists_gt_lebPt_zero hS hSt x₁
  have key := le_anisoPerimeter_of_lebPt hL hF (p := ![x₀, x₁, x₂])
    (v := ![fun _ => a, fun _ => b]) (c := ![0, 1, 0])
    (Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> simp <;> linarith)
    (fun k => by fin_cases k <;> simpa)
    (fun j => by fin_cases j <;> simpa)
  have hsum : (∑ k : Fin 2, (![fun _ => a, fun _ => b] : Fin 2 → Block 1) k 0 *
      ((![0, 1, 0] : Fin 3 → ℝ) k.castSucc - (![0, 1, 0] : Fin 3 → ℝ) k.succ)) = 1 := by
    simp [Fin.sum_univ_succ]
    linarith
  rw [hsum, ENNReal.ofReal_one] at key
  exact key

/-- Fact (ii), first half: a density-zero point between two density-one points
forces `P_L(F) ≥ 2`. -/
theorem two_le_anisoPerimeter {L F : Set (Block 1)} (hL : IsWulffShape L) (hL1 : volume L = 1)
    (hF : MeasurableSet F) (hFt : volume F ≠ ∞) {x₁ y x₂ : ℝ} (h1 : x₁ < y) (h2 : y < x₂)
    (hx₁ : LebPt (sec F) x₁ 1) (hy : LebPt (sec F) y 0) (hx₂ : LebPt (sec F) x₂ 1) :
    2 ≤ anisoPerimeter L F := by
  obtain ⟨a, b, hab, ha, hb, -, -⟩ := wulff_interval hL hL1
  have hS := measurableSet_sec hF
  have hSt : volume (sec F) ≠ ∞ := by rwa [volume_sec]
  obtain ⟨x₀, h01, hx₀⟩ := exists_lt_lebPt_zero hS hSt x₁
  obtain ⟨x₃, h23, hx₃⟩ := exists_gt_lebPt_zero hS hSt x₂
  have key := le_anisoPerimeter_of_lebPt hL hF (p := ![x₀, x₁, y, x₂, x₃])
    (v := ![fun _ => a, fun _ => b, fun _ => a, fun _ => b]) (c := ![0, 1, 0, 1, 0])
    (Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> simp <;> linarith)
    (fun k => by fin_cases k <;> simpa)
    (fun j => by fin_cases j <;> simpa)
  have hsum : (∑ k : Fin 4,
      (![fun _ => a, fun _ => b, fun _ => a, fun _ => b] : Fin 4 → Block 1) k 0 *
      ((![0, 1, 0, 1, 0] : Fin 5 → ℝ) k.castSucc - (![0, 1, 0, 1, 0] : Fin 5 → ℝ) k.succ)) =
      2 := by
    simp [Fin.sum_univ_succ]
    linarith
  rw [hsum] at key
  simpa using key

/-- Fact (ii), second half: otherwise the set is a.e. an interval. -/
theorem ae_eq_Ioo_of_no_triple {S : Set ℝ} (hS : MeasurableSet S) (hS0 : volume S ≠ 0)
    (hSt : volume S ≠ ∞)
    (hno : ∀ x₁ y x₂, x₁ < y → y < x₂ → LebPt S x₁ 1 → LebPt S x₂ 1 → ¬ LebPt S y 0) :
    ∃ α, S =ᵐ[volume] Ioo α (α + (volume S).toReal) := by
  have hae := ae_lebPt_cases hS
  set D := {x | LebPt S x 1} with hD
  have hgap : ∀ x₁ ∈ D, ∀ x₂ ∈ D, volume (Ioo x₁ x₂ \ S) = 0 := by
    intro x₁ h₁ x₂ h₂
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hae)
    simp only [mem_ofPred_eq, not_and_or, not_imp]
    exact Or.inr ⟨hy.2, hno x₁ y x₂ hy.1.1 hy.1.2 h₁ h₂⟩
  have hlen : ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₂ - x₁ ≤ (volume S).toReal := by
    intro x₁ h₁ x₂ h₂
    have := volume_le_of_diff_null (hgap x₁ h₁ x₂ h₂)
    rw [Real.volume_Ioo, ← ENNReal.ofReal_toReal hSt] at this
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 this
  obtain ⟨d, hd⟩ := exists_lebPt_one hS hS0
  have hne : D.Nonempty := ⟨d, hd⟩
  have hba : BddAbove D := ⟨d + (volume S).toReal, fun x hx => by linarith [hlen d hd x hx]⟩
  have hbb : BddBelow D := ⟨d - (volume S).toReal, fun x hx => by linarith [hlen x hx d hd]⟩
  have hαβ : sInf D ≤ sSup D := csInf_le_csSup hne hbb hba
  have h1 : volume (Ioo (sInf D) (sSup D) \ S) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hae)
    obtain ⟨x₁, hx₁, hx₁y⟩ := exists_lt_of_csInf_lt hne hy.1.1
    obtain ⟨x₂, hx₂, hyx₂⟩ := exists_lt_of_lt_csSup hne hy.1.2
    simp only [mem_ofPred_eq, not_and_or, not_imp]
    exact Or.inr ⟨hy.2, hno x₁ y x₂ hx₁y hyx₂ hx₁ hx₂⟩
  have h2 : volume (S \ Ioo (sInf D) (sSup D)) = 0 := by
    have hsub : S \ Ioo (sInf D) (sSup D) ⊆
        {x | ¬((x ∈ S → LebPt S x 1) ∧ (x ∉ S → LebPt S x 0))} ∪ {sInf D, sSup D} := by
      intro x hx
      by_cases hxD : x ∈ D
      · right
        have h3 : x ∈ Icc (sInf D) (sSup D) := ⟨csInf_le hbb hxD, le_csSup hba hxD⟩
        rw [← Icc_sdiff_Ioo_same hαβ]
        exact ⟨h3, hx.2⟩
      · left
        simp only [mem_ofPred_eq, not_and_or, not_imp]
        exact Or.inl ⟨hx.1, hxD⟩
    exact measure_mono_null hsub (measure_union_null (ae_iff.1 hae)
      ((Set.toFinite _).measure_zero _))
  have hae_eq : S =ᵐ[volume] Ioo (sInf D) (sSup D) := ae_eq_set.2 ⟨h2, h1⟩
  have hvol : volume S = volume (Ioo (sInf D) (sSup D)) := measure_congr hae_eq
  rw [Real.volume_Ioo] at hvol
  have : (volume S).toReal = sSup D - sInf D := by
    rw [hvol, ENNReal.toReal_ofReal (by linarith)]
  refine ⟨sInf D, ?_⟩
  rw [this, add_sub_cancel]
  exact hae_eq

end CubeWulffV2.OneDim

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

/-- The quantitative Wulff inequality on the line, as in the proof of Lemma 7. -/
theorem quantitativeWulff_one : QuantitativeWulff 1 (fmpConstant 1) := by
  intro L hL hL1 F hF hF0 hFt hP
  simp only [Nat.cast_one, div_one, Real.rpow_one, sub_self, Real.rpow_zero, one_mul,
    fmpConstant_one]
  set V := (volume F).toReal with hVdef
  have hV : 0 < V := ENNReal.toReal_pos hF0 hFt
  set P := (anisoPerimeter L F).toReal with hPdef
  have hP1 : 1 ≤ P := by
    have := ENNReal.toReal_mono hP (OneDim.one_le_anisoPerimeter hL hL1 hF hF0 hFt)
    simpa using this
  have hbdd : BddBelow (range fun z : Block 1 => (volume (F ∆ (z +ᵥ V • L))).toReal) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hA0 : 0 ≤ ⨅ z : Block 1, (volume (F ∆ (z +ᵥ V • L))).toReal :=
    le_ciInf fun _ => ENNReal.toReal_nonneg
  by_cases hP2 : 2 ≤ P
  · have hVL : volume (V • L) = ENNReal.ofReal V := by
      rw [Measure.addHaar_smul, hL1, mul_one]
      have : Module.finrank ℝ (Block 1) = 1 := Module.finrank_fin_fun ℝ
      rw [this, pow_one, abs_of_pos hV]
    have hle : (volume (F ∆ ((0 : Block 1) +ᵥ V • L))).toReal ≤ 2 * V := by
      have h1 : volume (F ∆ ((0 : Block 1) +ᵥ V • L)) ≤ volume F + ENNReal.ofReal V := by
        rw [zero_vadd, ← hVL]
        exact (measure_mono symmDiff_le_sup).trans (measure_union_le _ _)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hFt, ENNReal.ofReal_ne_top⟩) h1
      rw [ENNReal.toReal_add hFt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hV.le] at h2
      linarith
    have hA := (ciInf_le hbdd 0).trans hle
    have := pow_le_pow_left₀ hA0 hA 2
    nlinarith
  · have hno : ∀ x₁ y x₂, x₁ < y → y < x₂ → OneDim.LebPt (OneDim.sec F) x₁ 1 →
        OneDim.LebPt (OneDim.sec F) x₂ 1 → ¬ OneDim.LebPt (OneDim.sec F) y 0 := by
      intro x₁ y x₂ h1 h2 hx₁ hx₂ hy
      apply hP2
      have := ENNReal.toReal_mono hP
        (OneDim.two_le_anisoPerimeter hL hL1 hF hFt h1 h2 hx₁ hy hx₂)
      simpa using this
    have hS0 : volume (OneDim.sec F) ≠ 0 := by rwa [OneDim.volume_sec]
    have hSt : volume (OneDim.sec F) ≠ ∞ := by rwa [OneDim.volume_sec]
    obtain ⟨α, hα⟩ := OneDim.ae_eq_Ioo_of_no_triple (OneDim.measurableSet_sec hF) hS0 hSt hno
    rw [OneDim.volume_sec] at hα
    obtain ⟨a, b, hab, -, -, hIoo, hIcc⟩ := OneDim.wulff_interval hL hL1
    set z : Block 1 := fun _ => α - V * a with hz
    have hsecT : ∀ t, t ∈ OneDim.sec (z +ᵥ V • L) ↔ V⁻¹ * (t - α + V * a) ∈ OneDim.sec L := by
      intro t
      rw [OneDim.mem_sec, mem_vadd_set_iff_neg_vadd_mem,
        mem_smul_set_iff_inv_smul_mem₀ hV.ne', OneDim.mem_sec]
      have : V⁻¹ • (-z +ᵥ fun _ : Fin 1 => t) = fun _ : Fin 1 => V⁻¹ * (t - α + V * a) := by
        ext
        simp only [Pi.smul_apply, vadd_eq_add, Pi.add_apply, Pi.neg_apply, hz, smul_eq_mul]
        ring
      rw [this]
    have hsub1 : Ioo α (α + V) ⊆ OneDim.sec (z +ᵥ V • L) := by
      intro t ht
      rw [hsecT]
      apply hIoo
      have e : V⁻¹ * (t - α + V * a) = a + (t - α) / V := by field_simp; ring
      rw [e]
      have h1 : 0 < (t - α) / V := div_pos (by linarith [ht.1]) hV
      have h2 : (t - α) / V < 1 := (div_lt_one hV).2 (by linarith [ht.2])
      constructor <;> linarith
    have hsub2 : OneDim.sec (z +ᵥ V • L) ⊆ Icc α (α + V) := by
      intro t ht
      rw [hsecT] at ht
      have hu := hIcc ht
      have e : t = α + V * (V⁻¹ * (t - α + V * a) - a) := by field_simp; ring
      rw [e]
      constructor <;> nlinarith [hu.1, hu.2]
    have hzero : volume (F ∆ (z +ᵥ V • L)) = 0 := by
      rw [← OneDim.volume_sec]
      have hpre : OneDim.sec (F ∆ (z +ᵥ V • L)) =
          OneDim.sec F ∆ OneDim.sec (z +ᵥ V • L) := preimage_symmDiff _ _
      rw [hpre]
      refine le_antisymm ?_ bot_le
      calc volume (OneDim.sec F ∆ OneDim.sec (z +ᵥ V • L))
          ≤ volume (OneDim.sec F ∆ Ioo α (α + V)) +
            volume (Ioo α (α + V) ∆ OneDim.sec (z +ᵥ V • L)) := measure_symmDiff_le _ _ _
        _ = 0 := by
          rw [measure_symmDiff_eq_zero_iff.2 hα, zero_add]
          refine measure_mono_null ?_ ((Set.toFinite {α, α + V}).measure_zero volume)
          rw [← Icc_sdiff_Ioo_same (by linarith : α ≤ α + V)]
          intro t ht
          rcases mem_symmDiff.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (hsub1 h1) h2
          · exact ⟨hsub2 h1, h2⟩
    have hA : ⨅ z : Block 1, (volume (F ∆ (z +ᵥ V • L))).toReal ≤ 0 :=
      (ciInf_le hbdd z).trans (by rw [hzero]; simp)
    rw [le_antisymm hA hA0]
    have : 0 ≤ 2 ^ 2 * V ^ 2 * (P - 1) := mul_nonneg (by positivity) (by linarith)
    simpa using this

end CubeWulffV2
