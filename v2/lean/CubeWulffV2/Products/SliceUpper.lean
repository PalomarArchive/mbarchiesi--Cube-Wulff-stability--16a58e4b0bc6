module

public import CubeWulffV2.Products.Fubini

@[expose] public section

/-! The inequality `≤` in the slicing identity (49), by Fubini. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

namespace SliceUpper

/-- The restriction of a block test field to a section is a test field. -/
theorem isTestField_update {L : Set (Block d)} {ξ : ProdSpace d m → Block d}
    (hξ : IsBlockTestField L ξ) (i : Fin m) (x : ProdSpace d m) :
    IsTestField L (fun ζ : Block d => ξ (Function.update x i ζ)) where
  contDiff := hξ.contDiff.comp (contDiff_update 1 x i)
  hasCompactSupport := by
    refine HasCompactSupport.intro (hξ.hasCompactSupport.isCompact.image (continuous_apply i))
      fun ζ hζ => image_eq_zero_of_notMem_tsupport fun h => hζ ⟨Function.update x i ζ, h, ?_⟩
    exact Function.update_self i ζ x
  mem_closure ζ := hξ.mem_closure (Function.update x i ζ)

theorem blockDivergence_update (i : Fin m) (ξ : ProdSpace d m → Block d)
    (x : ProdSpace d m) (ζ : Block d) :
    blockDivergence i ξ (Function.update x i ζ) =
      divergence (fun ζ' : Block d => ξ (Function.update x i ζ')) ζ := by
  simp [blockDivergence]

theorem continuous_blockDivergence {ξ : ProdSpace d m → Block d} (hξ : ContDiff ℝ 1 ξ)
    (i : Fin m) : Continuous (blockDivergence i ξ) := by
  have h1 : blockDivergence i ξ =
      fun x => ∑ k : Fin d, fderiv ℝ ξ x (Pi.single i (Pi.single k 1)) k :=
    funext fun x => blockDivergence_eq (hξ.differentiable one_ne_zero x) i
  rw [h1]
  refine continuous_finsetSum _ fun k _ => ?_
  exact (continuous_apply k).comp
    ((hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem hasCompactSupport_blockDivergence {ξ : ProdSpace d m → Block d} (hξ : ContDiff ℝ 1 ξ)
    (hc : HasCompactSupport ξ) (i : Fin m) :
    HasCompactSupport (blockDivergence i ξ) := by
  have h1 : blockDivergence i ξ =
      (fun L : ProdSpace d m →L[ℝ] Block d =>
        ∑ k : Fin d, L (Pi.single i (Pi.single k 1)) k) ∘ fderiv ℝ ξ :=
    funext fun x => blockDivergence_eq (hξ.differentiable one_ne_zero x) i
  rw [h1]
  exact (hc.fderiv (𝕜 := ℝ)).comp_left (by simp)

theorem integrable_blockDivergence {ξ : ProdSpace d m → Block d} (hξ : ContDiff ℝ 1 ξ)
    (hc : HasCompactSupport ξ) (i : Fin m) :
    Integrable (blockDivergence i ξ) volume :=
  (continuous_blockDivergence hξ i).integrable_of_hasCompactSupport
    (hasCompactSupport_blockDivergence hξ hc i)

theorem ofReal_integral_eq_lintegral_pos_sub_neg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ a, f a ∂μ) =
      (∫⁻ a, ENNReal.ofReal (f a) ∂μ) - (∫⁻ a, ENNReal.ofReal (-f a) ∂μ) := by
  have h1 : (∫⁻ a, ENNReal.ofReal (f a) ∂μ) ≠ ∞ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hf.2).ne
  have h2 : (∫⁻ a, ENNReal.ofReal (-f a) ∂μ) ≠ ∞ :=
    ((lintegral_ofReal_le_lintegral_enorm (fun a => -f a)).trans_lt hf.neg.2).ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1,
    ENNReal.ofReal_toReal h2]

theorem measurable_setLIntegral_section {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) {H : ProdSpace d m → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun x => ∫⁻ ζ in blockSection E i x, H (Function.update x i ζ)) := by
  have h1 : (fun x => ∫⁻ ζ in blockSection E i x, H (Function.update x i ζ)) =
      lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i} (E.indicator H) := by
    ext x
    rw [lmarginal_singleton, ← lintegral_indicator (measurableSet_blockSection hE i x)]
    rfl
  rw [h1]
  exact (hH.indicator hE).lmarginal _

theorem lmarginal_sub_le (s : Finset (Fin m)) {a b : ProdSpace d m → ℝ≥0∞}
    (hb : Measurable b) (x₀ : ProdSpace d m) :
    lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s a x₀ -
      lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s b x₀ ≤
    lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s (fun x => a x - b x) x₀ := by
  rw [tsub_le_iff_right]
  calc lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s a x₀
      ≤ lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s
          (fun x => (a x - b x) + b x) x₀ :=
        lmarginal_mono (fun x => le_tsub_add) x₀
    _ = lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s (fun x => a x - b x) x₀ +
          lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s b x₀ := by
        unfold lmarginal
        exact lintegral_add_right _ (hb.comp measurable_updateFinset)

/-- Tonelli on a set, integrating first over the section (a self-contained copy of
`setLIntegral_eq_lmarginal_section`, so that this file only depends on Mathlib facts). -/
theorem setLIntegral_eq_lmarginal_section' {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) {H : ProdSpace d m → ℝ≥0∞} (hH : Measurable H) (x₀ : ProdSpace d m) :
    ∫⁻ x in E, H x = lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (fun x => ∫⁻ ζ in blockSection E i x, H (Function.update x i ζ)) x₀ := by
  rw [← lintegral_indicator hE, volume_pi, lintegral_eq_lmarginal_univ x₀]
  have : (Finset.univ : Finset (Fin m)) = {i}ᶜ ∪ {i} := by simp
  rw [this, lmarginal_union _ _ (hH.indicator hE) disjoint_compl_left]
  congr 1
  funext x
  rw [lmarginal_singleton, ← lintegral_indicator (measurableSet_blockSection hE i x)]
  rfl

end SliceUpper

open SliceUpper in
theorem blockPerimeter_le_slicedPerimeter (L : Set (Block d)) (i : Fin m)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) :
    blockPerimeter L i E ≤ slicedPerimeter L i E := by
  refine iSup₂_le fun ξ hξ => ?_
  have hf_cont : Continuous (blockDivergence i ξ) :=
    continuous_blockDivergence hξ.contDiff i
  have hf_int : IntegrableOn (blockDivergence i ξ) E volume :=
    (integrable_blockDivergence hξ.contDiff hξ.hasCompactSupport i).integrableOn
  have hp : Measurable fun x => ENNReal.ofReal (blockDivergence i ξ x) :=
    ENNReal.measurable_ofReal.comp hf_cont.measurable
  have hn : Measurable fun x => ENNReal.ofReal (-blockDivergence i ξ x) :=
    ENNReal.measurable_ofReal.comp hf_cont.neg.measurable
  rw [ofReal_integral_eq_lintegral_pos_sub_neg hf_int,
    setLIntegral_eq_lmarginal_section' hE i hp 0,
    setLIntegral_eq_lmarginal_section' hE i hn 0]
  refine (lmarginal_sub_le {i}ᶜ (measurable_setLIntegral_section hE i hn) 0).trans ?_
  refine lmarginal_mono (fun x => ?_) 0
  have hη : IsTestField L (fun ζ : Block d => ξ (Function.update x i ζ)) :=
    isTestField_update hξ i x
  have hη_int : IntegrableOn
      (fun ζ => divergence (fun ζ' : Block d => ξ (Function.update x i ζ')) ζ)
      (blockSection E i x) volume :=
    (integrable_divergence hη.contDiff hη.hasCompactSupport).integrableOn
  simp_rw [blockDivergence_update]
  rw [← ofReal_integral_eq_lintegral_pos_sub_neg hη_int]
  exact le_anisoPerimeter hη

end CubeWulffV2
