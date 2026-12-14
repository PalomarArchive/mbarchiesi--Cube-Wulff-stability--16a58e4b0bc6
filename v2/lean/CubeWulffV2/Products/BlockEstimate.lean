module

public import CubeWulffV2.Products.Tilt
public import CubeWulffV2.Products.Fit
public import CubeWulffV2.Products.ProductEntropy
public import CubeWulffV2.Products.DeficitIdentity

@[expose] public section

/-! Step 1 of the proof of Theorem 3, for one block: Lemma 8 and Lemma 7 on the
sections, integrated over the other variables. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

theorem ae_anisoPerimeter_blockSection_ne_top {L : Set (Block d)}
    (hL : (0 : Block d) ∈ closure L) (i : Fin m) {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E) (hS : slicedPerimeter L i E ≠ ∞) :
    ∀ᵐ x ∂volume.restrict E, anisoPerimeter L (blockSection E i x) ≠ ∞ := by
  let g : ProdSpace d m → ℝ≥0∞ :=
    fun x => anisoPerimeter L (blockSection E i x) / volume (blockSection E i x)
  have hg : Measurable g :=
    (measurable_anisoPerimeter_blockSection hL i hE hb).div (measurable_volume_blockSection hE i)
  have hgi : ∀ x ζ, g (Function.update x i ζ) = g x := by
    intro x ζ
    simp only [g, blockSection_update]
  have hmul : ∀ x, g x * volume (blockSection E i x) = anisoPerimeter L (blockSection E i x) := by
    intro x
    by_cases hv : volume (blockSection E i x) = 0
    · simp [hv, anisoPerimeter_of_volume_eq_zero hv]
    · exact ENNReal.div_mul_cancel hv (volume_blockSection_ne_top hb i x)
  have hint : ∫⁻ x in E, g x ≠ ∞ := by
    rw [setLIntegral_eq_lmarginal_mul_volume_section hE i hg hgi 0]
    simp_rw [hmul]
    exact hS
  filter_upwards [ae_lt_top hg hint] with x hx
  rw [← hmul x]
  exact ENNReal.mul_ne_top hx.ne (volume_blockSection_ne_top hb i x)

theorem ae_sectionDeficit_nonneg (hd : 1 ≤ d) (hW : QuantitativeWulff d (fmpConstant d))
    {L : Set (Block d)} (hL : IsWulffShape L) (hLvol : volume L = 1) (i : Fin m)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hS : slicedPerimeter L i E ≠ ∞) :
    ∀ᵐ x ∂volume.restrict E, 0 ≤ sectionDeficit L E i x := by
  filter_upwards [ae_sectionVolume_pos hE hb i,
    ae_anisoPerimeter_blockSection_ne_top hL.zero_mem_closure i hE hb hS] with x hv hP
  have hv0 : volume (blockSection E i x) ≠ 0 := by
    intro h0
    simp [sectionVolume, h0] at hv
  exact (fit_inequality hd hW hL hLvol (measurableSet_blockSection hE i x) hv0
    (volume_blockSection_ne_top hb i x) hP).1

theorem ae_restrict_blockMarginal_pos_on_blockSection {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E) (i : Fin m) :
    ∀ᵐ x ∂volume.restrict E,
      ∀ᵐ ζ ∂volume.restrict (blockSection E i x), 0 < blockMarginal E i ζ := by
  let N : Set (ProdSpace d m) := {x | ¬ 0 < blockMarginal E i (x i)}
  have hN : MeasurableSet N :=
    ((measurable_blockMarginal hE i).comp (measurable_pi_apply i) measurableSet_Ioi).compl
  have hEN : volume (E ∩ N) = 0 := by
    have h1 := ae_iff.1 (ae_blockMarginal_pos hE hb i)
    rwa [Measure.restrict_apply hN, inter_comm] at h1
  filter_upwards [ae_restrict_volume_blockSection_inter_eq_zero hE i hN hEN] with x hx
  have hM : MeasurableSet {a : Block d | ¬ 0 < blockMarginal E i a} :=
    (measurable_blockMarginal hE i measurableSet_Ioi).compl
  rw [ae_iff, Measure.restrict_apply hM, inter_comm]
  have hsec : blockSection E i x ∩ {a | ¬ 0 < blockMarginal E i a} = blockSection (E ∩ N) i x := by
    ext ζ
    simp [blockSection, N]
  rw [hsec]
  exact hx

theorem ae_restrict_integrableOn_log_blockMarginal_blockSection {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E) (i : Fin m) :
    ∀ᵐ x ∂volume.restrict E,
      IntegrableOn (fun ζ => Real.log (blockMarginal E i ζ)) (blockSection E i x) := by
  have hfm : Measurable (fun x : ProdSpace d m => Real.log (blockMarginal E i (x i))) :=
    Real.measurable_log.comp ((measurable_blockMarginal hE i).comp (measurable_pi_apply i))
  filter_upwards [ae_restrict_integrableOn_blockSection hE i hfm
    (integrableOn_log_blockMarginal hE hb i)] with x hx
  simpa using hx

theorem integrableOn_sqrt_sectionDeficit (hd : 1 ≤ d) (hW : QuantitativeWulff d (fmpConstant d))
    {L : Set (Block d)} (hL : IsWulffShape L) (hLvol : volume L = 1) (i : Fin m)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hS : slicedPerimeter L i E ≠ ∞) :
    IntegrableOn (fun x => Real.sqrt (sectionDeficit L E i x)) E := by
  have hg : IntegrableOn (fun x => sectionDeficit L E i x) E :=
    integrableOn_sectionDeficit hd hL.zero_mem_closure i hE hb hS
  have h1 : IntegrableOn (fun _ : ProdSpace d m => (1 : ℝ)) E :=
    integrableOn_const hb.measure_lt_top.ne
  refine (h1.add hg).mono' ?_ ?_
  · exact Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable
  · filter_upwards [ae_sectionDeficit_nonneg hd hW hL hLvol i hE hb hS] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    have hsq : 0 ≤ (Real.sqrt (sectionDeficit L E i x) - 1) ^ 2 := sq_nonneg _
    have hsq' : (Real.sqrt (sectionDeficit L E i x)) ^ 2 = sectionDeficit L E i x :=
      Real.sq_sqrt hx
    nlinarith [Real.sqrt_nonneg (sectionDeficit L E i x)]

theorem marginalOutside_le (L : Set (Block d)) (E : Set (ProdSpace d m)) (i : Fin m)
    (z : Block d) :
    marginalOutside L E i ≤ ∫ ζ in (z +ᵥ L)ᶜ, blockMarginal E i ζ := by
  refine ciInf_le ⟨0, ?_⟩ z
  rintro _ ⟨w, rfl⟩
  exact integral_nonneg (blockMarginal_nonneg E i)

/-- `γ τ_i ≤ I_i + Λ_d ∫ √(ψ(a_i) + a_i δ_i) v_i dy`. -/
theorem block_estimate (hd : 1 ≤ d) (hW : QuantitativeWulff d (fmpConstant d))
    {L : Set (Block d)} (hL : IsWulffShape L) (hLvol : volume L = 1) (i : Fin m)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hvol : volume E = 1) (hS : slicedPerimeter L i E ≠ ∞) :
    tiltConstant * marginalOutside L E i ≤
      -(∫ x in E, (Real.log (blockMarginal E i (x i)) + Real.log (sectionVolume E i x))) +
        fitConstant d * ∫ x in E, Real.sqrt (sectionDeficit L E i x) := by
  let f : ProdSpace d m → ℝ :=
    fun x => Real.log (blockMarginal E i (x i)) + Real.log (sectionVolume E i x)
  have hfm : Measurable f :=
    (Real.measurable_log.comp ((measurable_blockMarginal hE i).comp (measurable_pi_apply i))).add
      (Real.measurable_log.comp
        (ENNReal.measurable_toReal.comp (measurable_volume_blockSection hE i)))
  have hfint : IntegrableOn f E :=
    (integrableOn_log_blockMarginal hE hb i).add (integrableOn_log_sectionVolume hE hb i)
  have havg := setIntegral_sectionAverage hE hb i hfm hfint
  have hsqrt : IntegrableOn (fun x => Real.sqrt (sectionDeficit L E i x)) E :=
    integrableOn_sqrt_sectionDeficit hd hW hL hLvol i hE hb hS
  have hp1 : ∫ ζ, blockMarginal E i ζ = 1 := by
    rw [integral_blockMarginal hE hb i, hvol, ENNReal.toReal_one]
  have hae : ∀ᵐ x ∂volume.restrict E,
      tiltConstant * marginalOutside L E i ≤
        -((sectionVolume E i x)⁻¹ *
            ∫ ζ in blockSection E i x, f (Function.update x i ζ)) +
          fitConstant d * Real.sqrt (sectionDeficit L E i x) := by
    filter_upwards [ae_sectionVolume_pos hE hb i,
      ae_anisoPerimeter_blockSection_ne_top hL.zero_mem_closure i hE hb hS,
      ae_restrict_blockMarginal_pos_on_blockSection hE hb i,
      ae_restrict_integrableOn_log_blockMarginal_blockSection hE hb i] with x hv hP hppos hplog
    have hv0 : volume (blockSection E i x) ≠ 0 := by
      intro h0
      simp [sectionVolume, h0] at hv
    have hvtop : volume (blockSection E i x) ≠ ∞ := volume_blockSection_ne_top hb i x
    have hlog_eq : ∫ ζ in blockSection E i x,
        Real.log (sectionVolume E i x * blockMarginal E i ζ) =
        ∫ ζ in blockSection E i x, f (Function.update x i ζ) := by
      refine integral_congr_ae ?_
      filter_upwards [hppos] with ζ hζ
      simp only [f, Function.update_self, sectionVolume, blockSection_update]
      rw [Real.log_mul (show (volume (blockSection E i x)).toReal ≠ 0 from hv.ne') hζ.ne',
        add_comm]
    have h_all_z : ∀ z : Block d,
        (tiltConstant * marginalOutside L E i -
          (-((sectionVolume E i x)⁻¹ *
            ∫ ζ in blockSection E i x, f (Function.update x i ζ)))) *
          sectionVolume E i x ≤ (volume (blockSection E i x \ (z +ᵥ L))).toReal := by
      intro z
      have hG : MeasurableSet ((z +ᵥ L)ᶜ) := (isOpenMap_vadd z L hL.isOpen).measurableSet.compl
      have htilt := tilt_inequality (measurable_blockMarginal hE i) (blockMarginal_nonneg E i)
        (integrable_blockMarginal hE hb i) hp1 (measurableSet_blockSection hE i x) hv0 hvtop
        hppos hplog hG
      change tiltConstant * ∫ ζ in (z +ᵥ L)ᶜ, blockMarginal E i ζ ≤
        -(sectionVolume E i x)⁻¹ *
          (∫ ζ in blockSection E i x, Real.log (sectionVolume E i x * blockMarginal E i ζ)) +
        (volume (blockSection E i x ∩ (z +ᵥ L)ᶜ)).toReal / sectionVolume E i x at htilt
      rw [hlog_eq, ← sdiff_eq] at htilt
      have hmono : tiltConstant * marginalOutside L E i ≤
          tiltConstant * ∫ ζ in (z +ᵥ L)ᶜ, blockMarginal E i ζ :=
        mul_le_mul_of_nonneg_left (marginalOutside_le L E i z) tiltConstant_pos.le
      have hcomb := hmono.trans htilt
      have hdiv : tiltConstant * marginalOutside L E i -
          (-((sectionVolume E i x)⁻¹ *
            ∫ ζ in blockSection E i x, f (Function.update x i ζ))) ≤
          (volume (blockSection E i x \ (z +ᵥ L))).toReal / sectionVolume E i x := by
        linarith
      rwa [le_div_iff₀ hv] at hdiv
    have hinf : (tiltConstant * marginalOutside L E i -
          (-((sectionVolume E i x)⁻¹ *
            ∫ ζ in blockSection E i x, f (Function.update x i ζ)))) *
          sectionVolume E i x ≤
        sectionVolume E i x * fitConstant d * Real.sqrt (sectionDeficit L E i x) :=
      (le_ciInf h_all_z).trans
        (fit_inequality hd hW hL hLvol (measurableSet_blockSection hE i x) hv0 hvtop hP).2
    have hcancel : tiltConstant * marginalOutside L E i -
          (-((sectionVolume E i x)⁻¹ *
            ∫ ζ in blockSection E i x, f (Function.update x i ζ))) ≤
        fitConstant d * Real.sqrt (sectionDeficit L E i x) := by
      nlinarith
    linarith
  have hconst_int : IntegrableOn (fun _ : ProdSpace d m => tiltConstant * marginalOutside L E i) E :=
    integrableOn_const hb.measure_lt_top.ne
  have hneg_int : IntegrableOn (fun x =>
      -((sectionVolume E i x)⁻¹ * ∫ ζ in blockSection E i x, f (Function.update x i ζ))) E :=
    havg.1.neg
  have hsq_int : IntegrableOn (fun x => fitConstant d * Real.sqrt (sectionDeficit L E i x)) E :=
    hsqrt.const_mul (fitConstant d)
  have hrhs_int : IntegrableOn (fun x =>
      -((sectionVolume E i x)⁻¹ * ∫ ζ in blockSection E i x, f (Function.update x i ζ)) +
        fitConstant d * Real.sqrt (sectionDeficit L E i x)) E :=
    hneg_int.add hsq_int
  have hint_le := integral_mono_ae hconst_int hrhs_int hae
  rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_one, one_smul] at hint_le
  rw [integral_add hneg_int hsq_int, integral_neg, havg.2,
    integral_const_mul] at hint_le
  exact hint_le

end CubeWulffV2
