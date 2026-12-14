module

public import CubeWulffV2.Products.Basics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Lemma 7: how much of a set lies outside a translate of the Wulff shape, from the
quantitative Wulff inequality in dimension `d`. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d : ℕ}

private noncomputable def fitPsi (a : ℝ) : ℝ := a - 1 - Real.log a

private theorem fitPsi_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ fitPsi a := by
  unfold fitPsi
  linarith [Real.log_le_sub_one_of_pos ha]

private theorem hasDerivAt_fitPsi {x : ℝ} (hx : 0 < x) :
    HasDerivAt fitPsi (1 - x⁻¹) x := by
  unfold fitPsi
  exact ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx.ne')

private theorem fitPsi_antitoneOn : AntitoneOn fitPsi (Ioc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
  · exact fun x hx => (hasDerivAt_fitPsi hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_fitPsi hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_fitPsi hx.1).deriv]
    have : 1 ≤ x⁻¹ := (one_le_inv₀ hx.1).2 hx.2.le
    linarith

private theorem fitPsi_ge_of_le_half {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Real.log 2 - 1 / 2 ≤ fitPsi a := by
  have h1 : fitPsi (1 / 2) ≤ fitPsi a :=
    fitPsi_antitoneOn ⟨ha0, by linarith⟩ ⟨by norm_num, by norm_num⟩ ha
  have h2 : fitPsi (1 / 2) = Real.log 2 - 1 / 2 := by
    unfold fitPsi
    rw [one_div, Real.log_inv]
    ring
  linarith

private theorem sq_sub_div_two_le_fitPsi {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (1 - a) ^ 2 / 2 ≤ fitPsi a := by
  let g : ℝ → ℝ := fun x => fitPsi x - (1 - x) ^ 2 / 2
  have hg_deriv : ∀ x > 0, HasDerivAt g (-(x - 1) ^ 2 / x) x := by
    intro x hx
    have h1 := hasDerivAt_fitPsi hx
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2 / 2) (x - 1) x := by
      have := (((hasDerivAt_id' x).const_sub (1 : ℝ)).pow 2).div_const 2
      convert this using 1
      push_cast
      ring
    convert h1.sub h2 using 1
    field_simp
    ring
  have hanti : AntitoneOn g (Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
    · exact fun x hx => (hg_deriv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hg_deriv x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hg_deriv x hx.1).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hx.1.le
  have hg1 : g 1 = 0 := by
    simp [g, fitPsi]
  have hle := hanti ⟨ha0, ha1⟩ ⟨ zero_lt_one, le_rfl⟩ ha1
  dsimp [g] at hle hg1
  linarith

private theorem one_sub_pow_le_mul_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    1 - a ^ n ≤ (n : ℝ) * (1 - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have han : a ^ n ≤ 1 := pow_le_one₀ ha0 ha1
    have h1 : 1 - a ^ (n + 1) = (1 - a) + a * (1 - a ^ n) := by
      rw [pow_succ]
      ring
    have h2 : a * (1 - a ^ n) ≤ 1 * (1 - a ^ n) :=
      mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr han)
    push_cast
    linarith


/-- For sets of equal finite measure, the symmetric difference is twice the difference. -/
private theorem toReal_measure_symmDiff_eq_two_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : μ A = μ B) (hfin : μ A ≠ ∞) :
    (μ (A ∆ B)).toReal = 2 * (μ (A \ B)).toReal := by
  have h1 := measure_sdiff_add_inter (μ := μ) A hB
  have h2 := measure_sdiff_add_inter (μ := μ) B hA
  rw [inter_comm] at h2
  have hBfin : μ B ≠ ∞ := hAB ▸ hfin
  have hi : μ (A ∩ B) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have hd1 : μ (A \ B) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hfin
  have hd2 : μ (B \ A) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have e : μ (A \ B) = μ (B \ A) := by
    have : μ (A \ B) + μ (A ∩ B) = μ (B \ A) + μ (A ∩ B) := by rw [h1, h2, hAB]
    exact (ENNReal.add_left_inj hi).1 this
  rw [measure_symmDiff_eq hA.nullMeasurableSet hB.nullMeasurableSet, ENNReal.toReal_add hd1 hd2,
    ← e]
  ring

/-- Cauchy–Schwarz in `ℝ²`, in the form used for Lemma 7. -/
private theorem cauchySchwarz_aux (d C x u : ℝ) :
    (d * x + C / 2 * u) ^ 2 ≤ (C ^ 2 / 2 + 2 * d ^ 2) * (x ^ 2 / 2 + u ^ 2 / 2) := by
  nlinarith [sq_nonneg (d * u - C * x / 2)]

/-- Lemma 7, equation (53), multiplied by `|F|`, together with the nonnegativity of
`ψ(a) + a δ`. -/
theorem fit_inequality (hd : 1 ≤ d) (hW : QuantitativeWulff d (fmpConstant d))
    {L : Set (Block d)} (hL : IsWulffShape L) (hLvol : volume L = 1)
    {F : Set (Block d)} (hF : MeasurableSet F) (hF0 : volume F ≠ 0) (hFtop : volume F ≠ ∞)
    (hP : anisoPerimeter L F ≠ ∞) :
    0 ≤ fitDeficit L F ∧
      (⨅ z : Block d, (volume (F \ (z +ᵥ L))).toReal) ≤
        (volume F).toReal * fitConstant d * Real.sqrt (fitDeficit L F) := by
  classical
  set V := (volume F).toReal with hVdef
  set P := (anisoPerimeter L F).toReal with hPdef
  set C₀ := fmpConstant d with hC₀
  set Λ := fitConstant d with hΛdef
  have hVpos : 0 < V := ENNReal.toReal_pos hF0 hFtop
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hC₀pos : 0 < C₀ := fmpConstant_pos hd
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one (one_le_fitConstant d)
  set r := V ^ ((1 : ℝ) / d) with hrdef
  have hr : 0 < r := Real.rpow_pos_of_pos hVpos _
  have hrd : r ^ d = V := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hVpos.le, one_div,
      inv_mul_cancel₀ hdpos.ne', Real.rpow_one]
  have hpow : V ^ (((d : ℝ) - 1) / d) = V / r := by
    have : ((d : ℝ) - 1) / d = 1 - 1 / d := by field_simp
    rw [this, Real.rpow_sub hVpos, Real.rpow_one]
  have hlog : Real.log V / d = Real.log r := by
    rw [hrdef, Real.log_rpow hVpos]
    ring
  set δ := P / (d * V ^ (((d : ℝ) - 1) / d)) - 1 with hδdef
  set I2 := ⨅ z : Block d, (volume (F ∆ (z +ᵥ r • L))).toReal with hI2
  have hW' : I2 ^ 2 ≤ C₀ ^ 2 * V ^ 2 * δ := hW L hL hLvol F hF hF0 hFtop hP
  have hδ : 0 ≤ δ := by
    by_contra h
    push Not at h
    have : C₀ ^ 2 * V ^ 2 * δ < 0 := mul_neg_of_pos_of_neg (by positivity) h
    nlinarith [sq_nonneg I2]
  set a := r⁻¹ with hadef
  have ha : 0 < a := inv_pos.2 hr
  have hD : fitDeficit L F = fitPsi a + a * δ := by
    have e1 : fitDeficit L F = P / (d * V) - 1 + Real.log V / d := rfl
    rw [e1, hlog, hδdef, hpow, hadef]
    unfold fitPsi
    rw [Real.log_inv]
    field_simp
    ring
  have hψ := fitPsi_nonneg ha
  have hD0 : 0 ≤ fitDeficit L F := by
    rw [hD]
    exact add_nonneg hψ (mul_nonneg ha.le hδ)
  refine ⟨hD0, ?_⟩
  set Iη := ⨅ z : Block d, (volume (F \ (z +ᵥ L))).toReal with hIη
  -- measure-theoretic preliminaries
  have hLm : MeasurableSet L := hL.measurableSet
  have hBm : ∀ z : Block d, MeasurableSet (z +ᵥ r • L) := fun z =>
    (hLm.const_smul₀ r).const_vadd z
  have hvolrL : volume (r • L) = volume F := by
    rw [Measure.addHaar_smul_of_nonneg _ hr.le, Module.finrank_fin_fun, hLvol, mul_one, hrd,
      hVdef, ENNReal.ofReal_toReal hFtop]
  have hvolB : ∀ z : Block d, volume (z +ᵥ r • L) = volume F := fun z => by
    rw [measure_vadd, hvolrL]
  have hsymm : ∀ z : Block d, (volume (F ∆ (z +ᵥ r • L))).toReal =
      2 * (volume (F \ (z +ᵥ r • L))).toReal := fun z =>
    toReal_measure_symmDiff_eq_two_mul hF (hBm z) (hvolB z).symm hFtop
  have hI2le : I2 ≤ C₀ * V * Real.sqrt δ := by
    have h := Real.abs_le_sqrt hW'
    have e : C₀ ^ 2 * V ^ 2 * δ = (C₀ * V) ^ 2 * δ := by ring
    rw [e, Real.sqrt_mul' _ hδ, Real.sqrt_sq (by positivity)] at h
    exact (le_abs_self _).trans h
  have hηbdd : BddBelow (Set.range fun z : Block d => (volume (F \ (z +ᵥ L))).toReal) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have key : ∀ c : ℝ, (∀ z : Block d, (volume (F \ (z +ᵥ L))).toReal ≤
      (volume (F \ (z +ᵥ r • L))).toReal + c) → Iη ≤ c + C₀ / 2 * V * Real.sqrt δ := by
    intro c hc
    have h2 : 2 * (Iη - c) ≤ I2 := by
      apply le_ciInf
      intro z
      rw [hsymm z]
      have hle : Iη ≤ (volume (F \ (z +ᵥ L))).toReal := ciInf_le hηbdd z
      linarith [hc z]
    linarith
  have hInfV : Iη ≤ V := (ciInf_le hηbdd 0).trans
    (ENNReal.toReal_mono hFtop (measure_mono sdiff_subset))
  -- the constant
  have hΛsq : C₀ ^ 2 / 2 + 2 * (d : ℝ) ^ 2 ≤ Λ ^ 2 := by
    have h1 : Real.sqrt (C₀ ^ 2 / 2 + 2 * (d : ℝ) ^ 2) ≤ Λ := le_max_left _ _
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hu : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
  have finish : ∀ Y : ℝ, Iη ≤ V * Y → Y ^ 2 ≤ Λ ^ 2 * fitDeficit L F →
      Iη ≤ V * Λ * Real.sqrt (fitDeficit L F) := by
    intro Y h1 h2
    have h3 := Real.abs_le_sqrt h2
    rw [Real.sqrt_mul' _ hD0, Real.sqrt_sq hΛ0] at h3
    have h4 := (le_abs_self Y).trans h3
    calc Iη ≤ V * Y := h1
      _ ≤ V * (Λ * Real.sqrt (fitDeficit L F)) := mul_le_mul_of_nonneg_left h4 hVpos.le
      _ = V * Λ * Real.sqrt (fitDeficit L F) := by ring
  rcases le_or_gt r 1 with hr1 | hr1
  · -- `a ≥ 1`: `r • L ⊆ L`
    have ha1 : 1 ≤ a := (one_le_inv₀ hr).2 hr1
    have hsub : r • L ⊆ L := by
      rintro _ ⟨x, hx, rfl⟩
      exact hL.convex.smul_mem_of_zero_mem hL.zero_mem hx ⟨hr.le, hr1⟩
    have h1 := key 0 (fun z => by
      rw [add_zero]
      exact ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset hFtop)
        (measure_mono (sdiff_subset_sdiff_right (vadd_set_mono hsub))))
    refine finish (C₀ / 2 * Real.sqrt δ) (by linarith) ?_
    rw [hD, mul_pow, hu]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Λ) (sub_nonneg.2 ha1)) hδ,
      mul_nonneg (sq_nonneg Λ) hψ, mul_le_mul_of_nonneg_right hΛsq hδ,
      mul_nonneg (sq_nonneg (d : ℝ)) hδ, mul_nonneg (sq_nonneg C₀) hδ]
  · -- `a < 1`: `L ⊆ r • L`
    have ha1 : a < 1 := inv_lt_one_of_one_lt₀ hr1
    have hsub : L ⊆ r • L := fun x hx =>
      ⟨r⁻¹ • x, hL.convex.smul_mem_of_zero_mem hL.zero_mem hx
        ⟨by positivity, inv_le_one_of_one_le₀ hr1.le⟩,
        show r • r⁻¹ • x = x by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    have hV1 : 1 ≤ V := hrd ▸ one_le_pow₀ hr1.le
    have hVge : 1 ≤ volume F := by
      simpa using (ENNReal.ofReal_le_iff_le_toReal hFtop).2 hV1
    have hdiff : ∀ z : Block d, (volume ((z +ᵥ r • L) \ (z +ᵥ L))).toReal = V - 1 := by
      intro z
      rw [measure_sdiff (vadd_set_mono hsub) (hLm.const_vadd z).nullMeasurableSet
        (by rw [measure_vadd, hLvol]; exact ENNReal.one_ne_top), hvolB, measure_vadd, hLvol,
        ENNReal.toReal_sub_of_le hVge hFtop, ENNReal.toReal_one]
    have h1 := key (V - 1) (fun z => by
      have hcov : F \ (z +ᵥ L) ⊆ (F \ (z +ᵥ r • L)) ∪ ((z +ᵥ r • L) \ (z +ᵥ L)) := by
        intro x hx
        by_cases h : x ∈ z +ᵥ r • L
        · exact Or.inr ⟨h, hx.2⟩
        · exact Or.inl ⟨hx.1, h⟩
      have hS : volume (F \ (z +ᵥ r • L)) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hFtop
      have hT : volume ((z +ᵥ r • L) \ (z +ᵥ L)) ≠ ∞ :=
        measure_ne_top_of_subset sdiff_subset (by rw [hvolB]; exact hFtop)
      have hm : volume (F \ (z +ᵥ L)) ≤
          volume (F \ (z +ᵥ r • L)) + volume ((z +ᵥ r • L) \ (z +ᵥ L)) :=
        (measure_mono hcov).trans (measure_union_le _ _)
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS, hT⟩) hm
      rwa [ENNReal.toReal_add hS hT, hdiff z] at this)
    rcases le_or_gt (1 / 2) a with ha2 | ha2
    · -- `1/2 ≤ a < 1`
      have hVa : V * a ^ d = 1 := by
        rw [hadef, inv_pow, hrd, mul_inv_cancel₀ hVpos.ne']
      have hbern := one_sub_pow_le_mul_one_sub ha.le ha1.le d
      have hV1' : V - 1 ≤ V * ((d : ℝ) * (1 - a)) := by
        have e : V - 1 = V * (1 - a ^ d) := by rw [mul_sub, hVa, mul_one]
        rw [e]
        exact mul_le_mul_of_nonneg_left hbern hVpos.le
      refine finish ((d : ℝ) * (1 - a) + C₀ / 2 * Real.sqrt δ) ?_ ?_
      · linarith
      · have step1 : ((d : ℝ) * (1 - a) + C₀ / 2 * Real.sqrt δ) ^ 2 ≤
            (C₀ ^ 2 / 2 + 2 * (d : ℝ) ^ 2) * ((1 - a) ^ 2 / 2 + δ / 2) := by
          have := cauchySchwarz_aux (d : ℝ) C₀ (1 - a) (Real.sqrt δ)
          rwa [hu] at this
        have hpsi2 := sq_sub_div_two_le_fitPsi ha ha1.le
        have step2 : (1 - a) ^ 2 / 2 + δ / 2 ≤ fitDeficit L F := by
          rw [hD]
          linarith [mul_nonneg (sub_nonneg.2 ha2) hδ]
        refine step1.trans (mul_le_mul hΛsq step2 (by positivity) (sq_nonneg _))
    · -- `a < 1/2`
      have hc : 0 < Real.log 2 - 1 / 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h
        linarith
      have hΛ3 : 1 / (Real.log 2 - 1 / 2) ≤ Λ ^ 2 := by
        have h1 : 1 / Real.sqrt (Real.log 2 - 1 / 2) ≤ Λ := le_max_right _ _
        have := pow_le_pow_left₀ (by positivity) h1 2
        rwa [div_pow, Real.sq_sqrt hc.le, one_pow] at this
      have hDc : Real.log 2 - 1 / 2 ≤ fitDeficit L F := by
        rw [hD]
        have := fitPsi_ge_of_le_half ha ha2.le
        linarith [mul_nonneg ha.le hδ]
      refine finish 1 (by linarith) ?_
      calc (1 : ℝ) ^ 2 = 1 / (Real.log 2 - 1 / 2) * (Real.log 2 - 1 / 2) := by
            rw [one_div, inv_mul_cancel₀ hc.ne', one_pow]
        _ ≤ Λ ^ 2 * fitDeficit L F := mul_le_mul hΛ3 hDc hc.le (sq_nonneg _)

end CubeWulffV2
