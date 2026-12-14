module

public import CubeWulffV2.Products.Scaling
public import CubeWulffV2.Products.Fubini
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-! Step 2 of the proof of Theorem 3: approximation by bounded sets of unit volume
without increasing the perimeter in the limit. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

namespace Truncation

/-! ### The smooth transition function is Lipschitz -/

theorem exists_lipschitzWith_smoothTransition :
    ∃ C : NNReal, LipschitzWith C Real.smoothTransition := by
  have hcd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hd : Continuous (deriv Real.smoothTransition) := hcd.continuous_deriv le_rfl
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (K := Icc 0 1) isCompact_Icc fun x hx => ?_
    rcases not_and_or.1 hx with h | h
    · replace h := not_le.1 h
      have : Real.smoothTransition =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq]; simp
    · replace h := not_le.1 h
      have : Real.smoothTransition =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq]; simp
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support hsupp
  refine ⟨C.toNNReal,
    lipschitzWith_of_nnnorm_deriv_le (hcd.differentiable one_ne_zero) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hC x).trans (le_max_left _ _)

/-- A Lipschitz constant of `Real.smoothTransition`. -/
noncomputable def lipST : NNReal := Classical.choose exists_lipschitzWith_smoothTransition

theorem lipschitzWith_lipST : LipschitzWith lipST Real.smoothTransition :=
  Classical.choose_spec exists_lipschitzWith_smoothTransition

/-! ### A smooth proper Lipschitz function on `ProdSpace d m` -/

theorem abs_sqrt_one_add_sq_sub_le (a b : ℝ) : |√(1 + a ^ 2) - √(1 + b ^ 2)| ≤ |a - b| := by
  have hu := Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
  have hv := Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity)
  have huv : 1 + a * b ≤ √(1 + a ^ 2) * √(1 + b ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a - b)]
  apply sq_le_sq.1
  nlinarith

/-- The function `x ↦ ∑ᵢ ∑ₖ √(1 + x_{ik}²)`. -/
noncomputable def radial (x : ProdSpace d m) : ℝ := ∑ i, ∑ k, √(1 + (x i k) ^ 2)

theorem contDiff_radial {n : WithTop ℕ∞} : ContDiff ℝ n (radial (d := d) (m := m)) := by
  unfold radial
  refine ContDiff.sum fun i _ => ContDiff.sum fun k _ => ?_
  exact ContDiff.sqrt (contDiff_const.add ((contDiff_apply_apply ℝ ℝ i k).pow 2))
    (fun x => by positivity)

theorem continuous_radial : Continuous (radial (d := d) (m := m)) :=
  (contDiff_radial (n := 0)).continuous

theorem dist_radial_le (x y : ProdSpace d m) :
    dist (radial x) (radial y) ≤ (m * d : ℝ) * dist x y := by
  rw [Real.dist_eq, radial, radial, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i : Fin m, |∑ k, √(1 + (x i k) ^ 2) - ∑ k, √(1 + (y i k) ^ 2)| ≤ d * dist x y := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k : Fin d, |√(1 + (x i k) ^ 2) - √(1 + (y i k) ^ 2)| ≤ dist x y := by
      intro k
      refine (abs_sqrt_one_add_sq_sub_le _ _).trans ?_
      rw [dist_eq_norm]
      have h1 := norm_le_pi_norm (x - y) i
      have h2 := norm_le_pi_norm ((x - y) i) k
      simp only [Pi.sub_apply, Real.norm_eq_abs] at h1 h2 ⊢
      exact h2.trans h1
    refine (Finset.sum_le_sum fun k _ => this k).trans ?_
    simp
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  simp [mul_assoc]

theorem norm_le_radial (x : ProdSpace d m) : ‖x‖ ≤ radial x := by
  have h0 : 0 ≤ radial x := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    Real.sqrt_nonneg _
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun k => ?_
  rw [Real.norm_eq_abs]
  calc |x i k| ≤ √(1 + (x i k) ^ 2) := Real.abs_le_sqrt (by linarith)
    _ ≤ ∑ k, √(1 + (x i k) ^ 2) :=
        Finset.single_le_sum (f := fun k => √(1 + (x i k) ^ 2))
          (fun k _ => Real.sqrt_nonneg _) (Finset.mem_univ k)
    _ ≤ radial x :=
        Finset.single_le_sum (f := fun i => ∑ k, √(1 + (x i k) ^ 2))
          (fun i _ => Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _) (Finset.mem_univ i)

theorem isBounded_radial_le (t : ℝ) :
    Bornology.IsBounded {x : ProdSpace d m | radial x ≤ t} := by
  refine (Metric.isBounded_closedBall (x := (0 : ProdSpace d m)) (r := t)).subset fun x hx => ?_
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_radial x).trans hx

/-! ### Product rule for the divergence -/

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem divergence_smul {χ : V → ℝ} {X : V → V} {x : V} (hχ : DifferentiableAt ℝ χ x)
    (hX : DifferentiableAt ℝ X x) :
    divergence (fun y => χ y • X y) x = χ x * divergence X x + fderiv ℝ χ x (X x) := by
  have : (fun y => χ y • X y) = χ • X := rfl
  rw [divergence, this, fderiv_smul hχ hX, divergence]
  simp [ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]

end General

/-! ### The cutoff -/

/-- The cutoff, equal to `1` on `{radial ≤ s}` and to `0` on `{radial ≥ t}`. -/
noncomputable def cutoff (s t : ℝ) (x : ProdSpace d m) : ℝ :=
  Real.smoothTransition ((t - radial x) / (t - s))

theorem contDiff_cutoff (s t : ℝ) : ContDiff ℝ 1 (cutoff (d := d) (m := m) s t) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.sub contDiff_radial).div_const _)

theorem cutoff_nonneg (s t : ℝ) (x : ProdSpace d m) : 0 ≤ cutoff s t x :=
  Real.smoothTransition.nonneg _

theorem cutoff_le_one (s t : ℝ) (x : ProdSpace d m) : cutoff s t x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem cutoff_eq_one {s t : ℝ} (hst : s < t) {x : ProdSpace d m} (hx : radial x ≤ s) :
    cutoff s t x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.2 hst)]; linarith)

theorem cutoff_eq_zero {s t : ℝ} (hst : s < t) {x : ProdSpace d m} (hx : t ≤ radial x) :
    cutoff s t x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem norm_fderiv_cutoff_le {s t : ℝ} (hst : s < t) (x : ProdSpace d m) :
    ‖fderiv ℝ (cutoff s t) x‖ ≤ lipST * (m * d) / (t - s) := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hc : 0 ≤ (lipST : ℝ) * (m * d) / (t - s) := div_nonneg (by positivity) hts.le
  have hL : LipschitzWith (Real.toNNReal (lipST * (m * d) / (t - s)))
      (cutoff (d := d) (m := m) s t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ hc]
    calc dist (cutoff s t x) (cutoff s t y)
        ≤ lipST * dist ((t - radial x) / (t - s)) ((t - radial y) / (t - s)) :=
          lipschitzWith_lipST.dist_le_mul _ _
      _ = lipST * (dist (radial x) (radial y) / (t - s)) := by
          congr 1
          rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hts]
          congr 1
          rw [abs_sub_comm]; ring_nf
      _ ≤ lipST * ((m * d) * dist x y / (t - s)) := by
          gcongr; exact dist_radial_le x y
      _ = lipST * (m * d) / (t - s) * dist x y := by ring
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hL
  rwa [Real.coe_toNNReal _ hc] at this

theorem fderiv_cutoff_eq_zero {s t : ℝ} (hst : s < t) {x : ProdSpace d m}
    (hx : radial x ≤ s ∨ t ≤ radial x) : fderiv ℝ (cutoff s t) x = 0 := by
  rcases hx with hx | hx
  · refine IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [cutoff_eq_one hst hx]; exact cutoff_le_one s t y
  · refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [cutoff_eq_zero hst hx]; exact cutoff_nonneg s t y

/-! ### Truncations and the estimate `(⋆)` -/

/-- The truncation `E ∩ {radial ≤ s}`. -/
def trunc (E : Set (ProdSpace d m)) (s : ℝ) : Set (ProdSpace d m) := E ∩ {x | radial x ≤ s}

theorem measurableSet_trunc {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (s : ℝ) :
    MeasurableSet (trunc E s) :=
  hE.inter (measurableSet_le continuous_radial.measurable measurable_const)

theorem trunc_mono (E : Set (ProdSpace d m)) : Monotone (trunc E) :=
  fun _ _ h _ hx => ⟨hx.1, le_trans hx.2 h⟩

theorem trunc_subset (E : Set (ProdSpace d m)) (s : ℝ) : trunc E s ⊆ E := inter_subset_left

theorem isBounded_trunc (E : Set (ProdSpace d m)) (s : ℝ) : Bornology.IsBounded (trunc E s) :=
  (isBounded_radial_le s).subset inter_subset_right

theorem isTestField_cutoff_smul {K : Set (ProdSpace d m)} (hK : IsWulffShape K)
    {X : ProdSpace d m → ProdSpace d m} (hX : IsTestField K X) (s t : ℝ) :
    IsTestField K (fun x => cutoff s t x • X x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_cutoff s t).smul hX.contDiff
  · exact HasCompactSupport.smul_left (f := cutoff s t) hX.hasCompactSupport
  · intro x
    exact hK.convex_closure.smul_mem_of_zero_mem hK.zero_mem_closure (hX.mem_closure x)
      ⟨cutoff_nonneg s t x, cutoff_le_one s t x⟩

theorem setIntegral_trunc_le {K : Set (ProdSpace d m)} (hK : IsWulffShape K) {ρ : ℝ}
    (hρ : ∀ y ∈ closure K, ‖y‖ ≤ ρ)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hEfin : volume E ≠ ∞)
    (hP : anisoPerimeter K E ≠ ∞) {X : ProdSpace d m → ProdSpace d m} (hX : IsTestField K X)
    {B : ℝ} (hB : ∀ x, |divergence X x| ≤ B) {s t : ℝ} (hst : s < t) :
    ∫ x in trunc E s, divergence X x ≤ (anisoPerimeter K E).toReal +
      (lipST * (m * d) * ρ / (t - s) + B) * volume.real (trunc E t \ trunc E s) := by
  have hts : 0 < t - s := sub_pos.2 hst
  set χ := cutoff (d := d) (m := m) s t with hχdef
  set Y := fun x => χ x • X x with hYdef
  have hY : IsTestField K Y := isTestField_cutoff_smul hK hX s t
  have hdiffχ : ∀ x, DifferentiableAt ℝ χ x :=
    fun x => ((contDiff_cutoff s t).differentiable one_ne_zero) x
  have hdiffX : ∀ x, DifferentiableAt ℝ X x :=
    fun x => (hX.contDiff.differentiable one_ne_zero) x
  have hdivY : ∀ x, divergence Y x = χ x * divergence X x + fderiv ℝ χ x (X x) :=
    fun x => divergence_smul (hdiffχ x) (hdiffX x)
  set g := fun x => χ x * divergence X x with hgdef
  set h := fun x => fderiv ℝ χ x (X x) with hhdef
  have hg : Integrable g := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (contDiff_cutoff s t).continuous.mul (continuous_divergence hX.contDiff)
    · exact (hasCompactSupport_divergence hX.hasCompactSupport).mul_left
  have hYint := integrable_divergence hY.contDiff hY.hasCompactSupport
  have hh : Integrable h := by
    have : h = fun x => divergence Y x - g x := by
      funext x; simp only [hdivY, g, h]; ring
    rw [this]; exact hYint.sub hg
  have hPY : ∫ x in E, divergence Y x ≤ (anisoPerimeter K E).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hP).1 (le_anisoPerimeter (E := E) hY)
  have hsplit : ∫ x in E, divergence Y x = (∫ x in E, g x) + ∫ x in E, h x := by
    rw [← integral_add hg.integrableOn hh.integrableOn]
    exact setIntegral_congr_fun hE fun x _ => hdivY x
  have hTs := measurableSet_trunc hE s
  have hsub : trunc E s ⊆ trunc E t := trunc_mono E hst.le
  have hout : ∀ x ∈ E \ trunc E t, χ x = 0 ∧ fderiv ℝ χ x = 0 := by
    intro x hx
    have : t ≤ radial x := by
      by_contra hlt
      exact hx.2 ⟨hx.1, (not_le.1 hlt).le⟩
    exact ⟨cutoff_eq_zero hst this, fderiv_cutoff_eq_zero hst (Or.inr this)⟩
  have hgE : ∫ x in E, g x =
      (∫ x in trunc E s, divergence X x) + ∫ x in trunc E t \ trunc E s, g x := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE (trunc_subset E t)
      (fun x hx => by simp [g, (hout x hx).1]), ← integral_inter_add_sdiff hTs hg.integrableOn,
      inter_eq_right.2 hsub]
    congr 1
    exact setIntegral_congr_fun hTs fun x hx => by simp [g, χ, cutoff_eq_one hst hx.2]
  have hhE : ∫ x in E, h x = ∫ x in trunc E t \ trunc E s, h x := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE (trunc_subset E t)
      (fun x hx => by simp [h, (hout x hx).2]), ← integral_inter_add_sdiff hTs hh.integrableOn,
      inter_eq_right.2 hsub]
    rw [setIntegral_eq_zero_of_forall_eq_zero
      (fun x hx => by simp [h, χ, fderiv_cutoff_eq_zero hst (Or.inl hx.2)]), zero_add]
  set R := trunc E t \ trunc E s with hRdef
  have hRfin : volume R < ∞ :=
    (measure_mono (sdiff_subset.trans (trunc_subset E t))).trans_lt hEfin.lt_top
  have h1 : ‖∫ x in R, h x‖ ≤ (lipST * (m * d) * ρ / (t - s)) * volume.real R := by
    refine norm_setIntegral_le_of_norm_le_const hRfin fun x _ => ?_
    calc ‖h x‖ ≤ ‖fderiv ℝ χ x‖ * ‖X x‖ := (fderiv ℝ χ x).le_opNorm _
      _ ≤ (lipST * (m * d) / (t - s)) * ρ :=
          mul_le_mul (norm_fderiv_cutoff_le hst x) (hρ _ (hX.mem_closure x)) (norm_nonneg _)
            (div_nonneg (by positivity) hts.le)
      _ = lipST * (m * d) * ρ / (t - s) := by ring
  have h2 : ‖∫ x in R, g x‖ ≤ B * volume.real R := by
    refine norm_setIntegral_le_of_norm_le_const hRfin fun x _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg s t x)]
    calc χ x * |divergence X x| ≤ 1 * B :=
          mul_le_mul (cutoff_le_one s t x) (hB x) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  rw [Real.norm_eq_abs] at h1 h2
  have e1 := neg_abs_le (∫ x in R, h x)
  have e2 := neg_abs_le (∫ x in R, g x)
  have : (lipST * (m * d) * ρ / (t - s) + B) * volume.real R =
      lipST * (m * d) * ρ / (t - s) * volume.real R + B * volume.real R := by ring
  rw [this]
  linarith

/-! ### Choice of the radii -/

/-- A monotone function whose increment on `[a, b]` is smaller than `D (b - a)` has a point
`s ∈ [a, b)` with lower right Dini derivative at most `D`. -/
theorem exists_slope_le {M : ℝ → ℝ} (hM : Monotone M) {a b D : ℝ} (hab : a < b)
    (hD : M b - M a < D * (b - a)) :
    ∃ s ∈ Ico a b, ∀ δ > 0, ∃ t, s < t ∧ t < s + δ ∧ M t - M s ≤ D * (t - s) := by
  by_contra hcon
  push Not at hcon
  have hDpos : 0 < D := by
    have h1 := hM hab.le
    by_contra h
    push Not at h
    nlinarith
  set S := {s | s ∈ Icc a b ∧ M a + D * (s - a) ≤ M s} with hSdef
  have haS : a ∈ S := ⟨⟨le_rfl, hab.le⟩, by simp⟩
  have hbdd : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  set σ := sSup S with hσdef
  have haσ : a ≤ σ := le_csSup hbdd haS
  have hσb : σ ≤ b := csSup_le ⟨a, haS⟩ fun s hs => hs.1.2
  have hσ : M a + D * (σ - a) ≤ M σ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩
      (show σ - ε / D < σ by linarith [div_pos hε hDpos])
    have h1 := hs.2
    have h2 := hM (le_csSup hbdd hs)
    have h3 : D * (σ - s) < ε := by
      calc D * (σ - s) < D * (ε / D) := mul_lt_mul_of_pos_left (by linarith) hDpos
        _ = ε := by field_simp
    linarith
  rcases eq_or_lt_of_le hσb with heq | hlt
  · rw [heq] at hσ; linarith
  · obtain ⟨δ, hδ, hδt⟩ := hcon σ ⟨haσ, hlt⟩
    have hσt : σ < min (σ + δ / 2) b := lt_min (by linarith) hlt
    have htδ : min (σ + δ / 2) b < σ + δ := (min_le_left _ _).trans_lt (by linarith)
    have h1 := hδt _ hσt htδ
    have htS : min (σ + δ / 2) b ∈ S := ⟨⟨by linarith, min_le_right _ _⟩, by linarith⟩
    have := le_csSup hbdd htS
    linarith

theorem le_of_forall_pos_le_add_mul {x y k : ℝ} (hk : 0 ≤ k) (h : ∀ δ > 0, x ≤ y + k * δ) :
    x ≤ y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h (ε / (k + 1)) (by positivity)
  have h2 : k * (ε / (k + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem anisoPerimeter_trunc_le {K : Set (ProdSpace d m)} (hK : IsWulffShape K) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ∀ y ∈ closure K, ‖y‖ ≤ ρ)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hEfin : volume E ≠ ∞)
    (hP : anisoPerimeter K E ≠ ∞) {s D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ δ > 0, ∃ t, s < t ∧ t < s + δ ∧
      volume.real (trunc E t) - volume.real (trunc E s) ≤ D * (t - s)) :
    anisoPerimeter K (trunc E s) ≤
      ENNReal.ofReal ((anisoPerimeter K E).toReal + lipST * (m * d) * ρ * D) := by
  refine iSup₂_le fun X hX => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨B, hB⟩ := (continuous_divergence hX.contDiff).bounded_above_of_compact_support
    (hasCompactSupport_divergence hX.hasCompactSupport)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine le_of_forall_pos_le_add_mul (k := B * D) (mul_nonneg hB0 hD) fun δ hδ => ?_
  obtain ⟨t, hst, htδ, hM⟩ := hs δ hδ
  have hts : 0 < t - s := sub_pos.2 hst
  have hest := setIntegral_trunc_le hK hρ hE hEfin hP hX
    (fun x => by simpa [Real.norm_eq_abs] using hB x) hst
  have hfin : volume (trunc E t) ≠ ∞ :=
    (measure_mono (trunc_subset E t)).trans_lt hEfin.lt_top |>.ne
  rw [measureReal_sdiff (trunc_mono E hst.le) (measurableSet_trunc hE s) hfin] at hest
  have hC : 0 ≤ (lipST : ℝ) * (m * d) * ρ := by positivity
  have hc : 0 ≤ (lipST : ℝ) * (m * d) * ρ / (t - s) + B := by positivity
  calc ∫ x in trunc E s, divergence X x
      ≤ (anisoPerimeter K E).toReal + (lipST * (m * d) * ρ / (t - s) + B) *
          (volume.real (trunc E t) - volume.real (trunc E s)) := hest
    _ ≤ (anisoPerimeter K E).toReal + (lipST * (m * d) * ρ / (t - s) + B) * (D * (t - s)) := by
        gcongr
    _ = (anisoPerimeter K E).toReal + lipST * (m * d) * ρ * D + B * D * (t - s) := by
        field_simp
        ring
    _ ≤ (anisoPerimeter K E).toReal + lipST * (m * d) * ρ * D + B * D * δ := by
        gcongr; linarith

/-! ### Continuity of dilations -/

open Filter Topology in
theorem volume_smul_ne_top {A : Set (ProdSpace d m)} (hA : volume A ≠ ∞) {r : ℝ} (hr : 0 ≤ r) :
    volume (r • A) ≠ ∞ := by
  rw [Measure.addHaar_smul_of_nonneg volume hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA

theorem toReal_volume_smul (A : Set (ProdSpace d m)) {r : ℝ} (hr : 0 ≤ r) :
    (volume (r • A)).toReal = r ^ Module.finrank ℝ (ProdSpace d m) * (volume A).toReal := by
  rw [Measure.addHaar_smul_of_nonneg volume hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

open Filter Topology in
theorem eventually_subset_smul_open {Kc U : Set (ProdSpace d m)} (hK : IsCompact Kc)
    (hU : IsOpen U) (hKU : Kc ⊆ U) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc1 : Tendsto c atTop (𝓝 1)) : ∀ᶠ k in atTop, Kc ⊆ c k • U := by
  let idMap := ContinuousMap.id (ProdSpace d m)
  have hcinv : Tendsto (fun k => (c k)⁻¹) atTop (𝓝 1) := by
    simpa using hc1.inv₀ one_ne_zero
  have hmaps : Tendsto (fun k => (c k)⁻¹ • idMap) atTop (𝓝 idMap) := by
    simpa using hcinv.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => idMap) atTop (𝓝 idMap))
  filter_upwards [hmaps.eventually (ContinuousMap.eventually_mapsTo hK hU
    (show MapsTo idMap Kc U from hKU))] with k hk
  intro x hx
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (hc k).ne']
  exact hk hx

open Filter Topology in
theorem tendsto_volume_smul_symmDiff_open {U : Set (ProdSpace d m)} (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc1 : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun k => (volume ((c k • U) ∆ U)).toReal) atTop (𝓝 0) := by
  have hvol : Tendsto (fun k => (volume (c k • U)).toReal) atTop (𝓝 (volume U).toReal) := by
    have : (fun k => (volume (c k • U)).toReal) =
        fun k => c k ^ Module.finrank ℝ (ProdSpace d m) * (volume U).toReal :=
      funext fun k => toReal_volume_smul U (hc k).le
    rw [this]
    simpa using (hc1.pow (Module.finrank ℝ (ProdSpace d m))).mul_const (volume U).toReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Kc, hKU, hK, hdiff⟩ := hU.measurableSet.exists_isCompact_sdiff_lt hfin
    (ENNReal.ofReal_ne_zero_iff.mpr (show 0 < ε / 4 by positivity))
  have hsmall := ENNReal.toReal_lt_of_lt_ofReal hdiff
  change volume.real (U \ Kc) < ε / 4 at hsmall
  rw [measureReal_sdiff hKU hK.isClosed.measurableSet hfin] at hsmall
  filter_upwards [eventually_subset_smul_open hK hU hKU hc hc1,
    hvol.eventually_lt_const (show (volume U).toReal < (volume U).toReal + ε / 2 by linarith)]
    with k hk hclose
  have hfin' := volume_smul_ne_top hfin (hc k).le
  have htriangle := measureReal_symmDiff_le (μ := volume) (s := c k • U)
    (t := Kc) U hfin' (measure_ne_top_of_subset hKU hfin)
  rw [symmDiff_of_ge hk, symmDiff_of_le hKU,
    measureReal_sdiff hk hK.isClosed.measurableSet hfin',
    measureReal_sdiff hKU hK.isClosed.measurableSet hfin] at htriangle
  simp only [Measure.real] at htriangle hsmall
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
    (show (volume ((c k • U) ∆ U)).toReal < ε by linarith)

open Filter Topology in
/-- Continuity of dilations in symmetric-difference volume. -/
theorem tendsto_volume_smul_symmDiff {E : Set (ProdSpace d m)}
    (hE : NullMeasurableSet E volume) (hfin : volume E ≠ ⊤) {c : ℕ → ℝ}
    (hc : ∀ k, 0 < c k) (hc1 : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun k => (volume ((c k • E) ∆ E)).toReal) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k => c k ^ Module.finrank ℝ (ProdSpace d m)) atTop (𝓝 1) := by
    simpa using hc1.pow (Module.finrank ℝ (ProdSpace d m))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU, hUfin, hUE⟩ := hE.exists_isOpen_symmDiff_lt hfin
    (ENNReal.ofReal_ne_zero_iff.mpr (show 0 < ε / 8 by positivity))
  have hsmall := ENNReal.toReal_lt_of_lt_ofReal hUE
  have hconv := tendsto_volume_smul_symmDiff_open hU hUfin.ne hc hc1
  filter_upwards [hpow.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    hconv.eventually_lt_const (show 0 < ε / 2 by positivity)] with k hck hdist
  have hfinE := volume_smul_ne_top hfin (hc k).le
  have hfinU := volume_smul_ne_top hUfin.ne (hc k).le
  have h₁ := measureReal_symmDiff_le (μ := volume) (s := c k • E)
    (t := c k • U) E hfinE hfinU
  have h₂ := measureReal_symmDiff_le (μ := volume) (s := c k • U)
    (t := U) E hfinU hUfin.ne
  simp only [Measure.real] at h₁ h₂
  rw [← Set.smul_set_symmDiff₀ (hc k).ne', toReal_volume_smul _ (hc k).le,
    symmDiff_comm E U] at h₁
  have herror := mul_le_mul_of_nonneg_right hck.le (show 0 ≤ (volume (U ∆ E)).toReal from
    ENNReal.toReal_nonneg)
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
    (show (volume ((c k • E) ∆ E)).toReal < ε by linarith)

/-! ### Assembly for a measurable set -/

open Filter Topology in
theorem exists_bounded_unit_approx_of_measurableSet (hd : 1 ≤ d) (hm : 1 ≤ m)
    {K : Set (ProdSpace d m)} (hK : IsWulffShape K) {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (hvol : volume E = 1) (hP : anisoPerimeter K E ≠ ∞) :
    ∃ F : ℕ → Set (ProdSpace d m),
      (∀ k, MeasurableSet (F k) ∧ Bornology.IsBounded (F k) ∧ volume (F k) = 1 ∧
        anisoPerimeter K (F k) ≠ ∞) ∧
      Tendsto (fun k => (volume (F k ∆ E)).toReal) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        (anisoPerimeter K (F k)).toReal ≤ (anisoPerimeter K E).toReal + ε := by
  -- the dimension
  set N := Module.finrank ℝ (ProdSpace d m) with hNdef
  have hN : 0 < N := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Module.finrank_pos
  -- a bound on `closure K`
  obtain ⟨ρ', hρ'⟩ := hK.isBounded.closure.exists_norm_le
  have hρ0 : 0 ≤ max ρ' 0 := le_max_right _ _
  have hρ : ∀ y ∈ closure K, ‖y‖ ≤ max ρ' 0 := fun y hy => (hρ' y hy).trans (le_max_left _ _)
  have hEfin : volume E ≠ ∞ := by rw [hvol]; exact ENNReal.one_ne_top
  set C : ℝ := lipST * (m * d) * max ρ' 0 with hCdef
  have hC0 : 0 ≤ C := by positivity
  -- the volumes of the truncations
  set M : ℝ → ℝ := fun s => volume.real (trunc E s) with hMdef
  have hTfin : ∀ s, volume (trunc E s) ≠ ∞ :=
    fun s => measure_ne_top_of_subset (trunc_subset E s) hEfin
  have hMmono : Monotone M := fun s t hst => measureReal_mono (trunc_mono E hst) (hTfin t)
  have hM1 : ∀ s, M s ≤ 1 := fun s => by
    have := measureReal_mono (μ := volume) (trunc_subset E s) hEfin
    simpa [M, Measure.real, hvol] using this
  have hM0 : ∀ s, 0 ≤ M s := fun s => measureReal_nonneg
  have hUnion : ⋃ n : ℕ, trunc E n = E := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩; exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (radial x)
      exact ⟨n, hx, hn⟩
  have hMn : Tendsto (fun n : ℕ => M n) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := volume) (s := fun n : ℕ => trunc E n)
      (fun i j hij => trunc_mono E (Nat.cast_le.2 hij))
    rw [hUnion, hvol] at h1
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
  obtain ⟨R₀, hR₀⟩ :=
    eventually_atTop.1 (hMn.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)))
  -- the radii
  set a : ℕ → ℝ := fun n => (n : ℝ) + R₀ + 1 with hadef
  have ha_pos : ∀ n, 0 < a n := fun n => by positivity
  have hsel : ∀ n : ℕ, ∃ s, a n ≤ s ∧ ∀ δ > 0, ∃ t, s < t ∧ t < s + δ ∧
      M t - M s ≤ (2 / a n) * (t - s) := by
    intro n
    have hab : a n < 2 * a n := by linarith [ha_pos n]
    have hD : M (2 * a n) - M (a n) < (2 / a n) * (2 * a n - a n) := by
      have hne := (ha_pos n).ne'
      have : (2 / a n) * (2 * a n - a n) = 2 := by field_simp; ring
      rw [this]; linarith [hM1 (2 * a n), hM0 (a n)]
    obtain ⟨s, hs, hs'⟩ := exists_slope_le hMmono hab hD
    exact ⟨s, hs.1, hs'⟩
  choose s hs1 hs2 using hsel
  have hPT : ∀ n, anisoPerimeter K (trunc E (s n)) ≤
      ENNReal.ofReal ((anisoPerimeter K E).toReal + C * (2 / a n)) :=
    fun n => anisoPerimeter_trunc_le hK hρ0 hρ hE hEfin hP
      (div_nonneg zero_le_two (ha_pos n).le) (hs2 n)
  have hR₀a : ∀ n : ℕ, (R₀ : ℝ) ≤ a n := fun n => by simp only [a]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hna : ∀ n : ℕ, (n : ℝ) ≤ a n := fun n => by simp only [a]; linarith [(R₀.cast_nonneg : (0:ℝ) ≤ R₀)]
  have hMs_half : ∀ n, 1 / 2 < M (s n) := fun n =>
    (hR₀ R₀ le_rfl).trans_le (hMmono ((hR₀a n).trans (hs1 n)))
  have hMs : Tendsto (fun n => M (s n)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hMn tendsto_const_nhds
      (fun n => hMmono ((hna n).trans (hs1 n))) (fun n => hM1 _)
  have hMs_pos : ∀ n, 0 < M (s n) := fun n => by linarith [hMs_half n]
  -- the dilation factors
  set lam : ℕ → ℝ := fun n => (M (s n))⁻¹ ^ ((N : ℝ)⁻¹) with hlamdef
  have hlam_pos : ∀ n, 0 < lam n := fun n => Real.rpow_pos_of_pos (inv_pos.2 (hMs_pos n)) _
  have hlam_pow : ∀ n, lam n ^ N = (M (s n))⁻¹ := fun n =>
    Real.rpow_inv_natCast_pow (inv_nonneg.2 (hMs_pos n).le) hN.ne'
  have hlam1 : Tendsto lam atTop (𝓝 1) := by
    have := (hMs.inv₀ one_ne_zero).rpow_const (p := (N : ℝ)⁻¹) (Or.inl (by norm_num))
    simpa [lam] using this
  refine ⟨fun n => lam n • trunc E (s n), fun n => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (measurableSet_trunc hE _).const_smul₀ _
  · exact (isBounded_trunc E _).smul₀ _
  · rw [Measure.addHaar_smul_of_nonneg volume (hlam_pos n).le, hlam_pow n,
      ← ENNReal.ofReal_toReal (hTfin (s n)), ← ENNReal.ofReal_mul (inv_nonneg.2 (hMs_pos n).le)]
    change ENNReal.ofReal ((M (s n))⁻¹ * M (s n)) = 1
    rw [inv_mul_cancel₀ (hMs_pos n).ne', ENNReal.ofReal_one]
  · rw [anisoPerimeter_smul K _ (hlam_pos n)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hPT n))
  · have hpowt : Tendsto (fun n => lam n ^ N) atTop (𝓝 1) := by simpa using hlam1.pow N
    have h1 : Tendsto (fun n => lam n ^ N * (1 - M (s n))) atTop (𝓝 0) := by
      simpa using hpowt.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hMs)
    have h2 := tendsto_volume_smul_symmDiff hE.nullMeasurableSet hEfin hlam_pos hlam1
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_) (by simpa using h1.add h2)
    have h := measureReal_symmDiff_le (μ := volume) (s := lam n • trunc E (s n))
      (t := lam n • E) E (volume_smul_ne_top (hTfin _) (hlam_pos n).le)
      (volume_smul_ne_top hEfin (hlam_pos n).le)
    rw [← Set.smul_set_symmDiff₀ (hlam_pos n).ne', symmDiff_of_le (trunc_subset E (s n))] at h
    simp only [Measure.real] at h
    rw [toReal_volume_smul _ (hlam_pos n).le] at h
    have hdiff : (volume (E \ trunc E (s n))).toReal = 1 - M (s n) := by
      have := measureReal_sdiff (μ := volume) (trunc_subset E (s n))
        (measurableSet_trunc hE (s n)) hEfin
      rw [show volume.real E = 1 by simp [Measure.real, hvol]] at this
      exact this
    rw [hdiff] at h
    exact h
  · intro ε hε
    have ha : Tendsto (fun n => 2 / a n) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (R₀ : ℝ)))).atTop_add tendsto_const_nhds
    have hlim : Tendsto (fun n => lam n ^ (N - 1) * ((anisoPerimeter K E).toReal + C * (2 / a n)))
        atTop (𝓝 ((anisoPerimeter K E).toReal)) := by
      simpa using (hlam1.pow (N - 1)).mul (tendsto_const_nhds.add (ha.const_mul C))
    filter_upwards [hlim.eventually (gt_mem_nhds
      (show (anisoPerimeter K E).toReal < (anisoPerimeter K E).toReal + ε by linarith))] with n hn
    refine le_trans ?_ hn.le
    rw [anisoPerimeter_smul K _ (hlam_pos n), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (hlam_pos n).le _)]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hC0 (div_nonneg zero_le_two (ha_pos n).le)))
      (hPT n)

end Truncation

theorem exists_bounded_unit_approx (hd : 1 ≤ d) (hm : 1 ≤ m) {K : Set (ProdSpace d m)}
    (hK : IsWulffShape K) {E : Set (ProdSpace d m)} (hE : NullMeasurableSet E volume)
    (hvol : volume E = 1) (hP : anisoPerimeter K E ≠ ∞) :
    ∃ F : ℕ → Set (ProdSpace d m),
      (∀ k, MeasurableSet (F k) ∧ Bornology.IsBounded (F k) ∧ volume (F k) = 1 ∧
        anisoPerimeter K (F k) ≠ ∞) ∧
      Filter.Tendsto (fun k => (volume (F k ∆ E)).toReal) Filter.atTop (nhds 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        (anisoPerimeter K (F k)).toReal ≤ (anisoPerimeter K E).toReal + ε := by
  obtain ⟨F, hF1, hF2, hF3⟩ := Truncation.exists_bounded_unit_approx_of_measurableSet hd hm hK
    (measurableSet_toMeasurable volume E) (by rw [measure_toMeasurable, hvol])
    (by rwa [anisoPerimeter_congr_ae hE.toMeasurable_ae_eq])
  have hae := hE.toMeasurable_ae_eq
  refine ⟨F, hF1, ?_, ?_⟩
  · refine hF2.congr fun k => ?_
    rw [measure_congr ((Filter.EventuallyEqSet.refl _ (F k)).symmDiff hae)]
  · intro ε hε
    filter_upwards [hF3 ε hε] with k hk
    rwa [anisoPerimeter_congr_ae hae] at hk

end CubeWulffV2
