module

public import CubeWulffV2.Products.SliceLower

@[expose] public section

/-! The decomposition (47) of the deficit, block by block. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

namespace DeficitIdentity

theorem abs_log_mul_self_le (t : ℝ) (ht : 0 ≤ t) : |Real.log t| * t ≤ t ^ 2 + 1 := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  rcases le_or_gt t 1 with h1 | h1
  · have := Real.abs_log_mul_self_lt t h h1
    rw [abs_mul, abs_of_pos h] at this
    nlinarith
  · have hl : 0 ≤ Real.log t := Real.log_nonneg h1.le
    have := Real.log_le_sub_one_of_pos h
    rw [abs_of_nonneg hl]
    nlinarith

/-- The ratio `s / v` integrates on `E` to the sliced perimeter. -/
theorem setLIntegral_div {L : Set (Block d)} (hL : (0 : Block d) ∈ closure L) (i : Fin m)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E) :
    ∫⁻ x in E, anisoPerimeter L (blockSection E i x) / volume (blockSection E i x) =
      slicedPerimeter L i E := by
  have hs := measurable_anisoPerimeter_blockSection hL i hE hb
  have hv := measurable_volume_blockSection hE i
  rw [setLIntegral_eq_lmarginal_mul_volume_section hE i
    (g := fun x => anisoPerimeter L (blockSection E i x) / volume (blockSection E i x)) (hs.div hv)
    (fun x ζ => by simp only [blockSection_update]) 0]
  unfold slicedPerimeter
  congr 1
  funext x
  by_cases h0 : volume (blockSection E i x) = 0
  · rw [h0, anisoPerimeter_of_volume_eq_zero h0]
    simp
  · exact ENNReal.div_mul_cancel h0 (volume_blockSection_ne_top hb i x)

theorem integrableOn_log (i : Fin m) {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) :
    IntegrableOn (fun x => Real.log (sectionVolume E i x)) E := by
  have hv := measurable_volume_blockSection hE i
  have hlm : Measurable (fun x => Real.log (sectionVolume E i x)) :=
    Real.measurable_log.comp hv.ennreal_toReal
  refine ⟨hlm.aestronglyMeasurable, ?_⟩
  show ∫⁻ x in E, ‖Real.log (sectionVolume E i x)‖ₑ < ∞
  rw [setLIntegral_eq_lmarginal_mul_volume_section hE i hlm.enorm
    (fun x ζ => by simp only [sectionVolume, blockSection_update]) 0]
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  set M : ℝ := (volume (Metric.closedBall (0 : Block d) R)).toReal
  set C : ℝ := M ^ 2 + 1
  -- pointwise bound
  have hsub : ∀ x, blockSection E i x ⊆ Metric.closedBall (0 : Block d) R := by
    intro x ζ hζ
    have := hR hζ
    simp only [Metric.mem_closedBall, dist_zero_right] at this ⊢
    calc ‖ζ‖ = ‖Function.update x i ζ i‖ := by simp
      _ ≤ ‖Function.update x i ζ‖ := norm_le_pi_norm _ i
      _ ≤ R := this
  have hbound : ∀ x, ‖Real.log (sectionVolume E i x)‖ₑ * volume (blockSection E i x) ≤
      ENNReal.ofReal C := by
    intro x
    have hne := volume_blockSection_ne_top hb i x
    have hle : sectionVolume E i x ≤ M :=
      ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono (hsub x))
    have h0 : 0 ≤ sectionVolume E i x := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hne, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_log_mul_self_le _ h0
    have : sectionVolume E i x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 hle 2
    unfold sectionVolume at *
    simp only [C]
    linarith
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C))
    (measure_closedBall_lt_top (x := (0 : (j : ↥({i}ᶜ : Finset (Fin m))) → Block d)) (r := R)
      (μ := Measure.pi fun _ => volume)))
  unfold lmarginal
  rw [← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun z => ?_
  set y := Function.updateFinset (0 : ProdSpace d m) ({i}ᶜ : Finset (Fin m)) z
  by_cases hz : z ∈ Metric.closedBall (0 : (j : ↥({i}ᶜ : Finset (Fin m))) → Block d) R
  · rw [indicator_of_mem hz]
    exact hbound y
  · have hempty : blockSection E i y = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun ζ hζ => hz ?_
      have h1 := hR hζ
      simp only [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      have hR0 : 0 ≤ R := (norm_nonneg _).trans h1
      refine (pi_norm_le_iff_of_nonneg hR0).2 fun j => ?_
      have hj : (j : Fin m) ≠ i := fun h => Finset.mem_compl.1 j.2 (Finset.mem_singleton.2 h)
      have := (pi_norm_le_iff_of_nonneg hR0).1 h1 j
      simpa [y, Function.updateFinset_def, j.2, hj] using this
    show ‖Real.log (sectionVolume E i y)‖ₑ * volume (blockSection E i y) ≤ _
    rw [hempty]
    simp

theorem sectionDeficit_eq (_hd : 1 ≤ d) (L : Set (Block d)) (E : Set (ProdSpace d m))
    (i : Fin m) (x : ProdSpace d m) :
    sectionDeficit L E i x =
      (anisoPerimeter L (blockSection E i x) / volume (blockSection E i x)).toReal / d - 1 +
        Real.log (sectionVolume E i x) / d := by
  unfold sectionDeficit fitDeficit sectionVolume
  rw [ENNReal.toReal_div, mul_comm, ← div_div]

theorem integrableOn_ratio {L : Set (Block d)} (hL : (0 : Block d) ∈ closure L) (i : Fin m)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hS : slicedPerimeter L i E ≠ ∞) :
    IntegrableOn (fun x => (anisoPerimeter L (blockSection E i x) /
        volume (blockSection E i x)).toReal) E ∧
      ∫ x in E, (anisoPerimeter L (blockSection E i x) / volume (blockSection E i x)).toReal =
        (slicedPerimeter L i E).toReal := by
  have hm : Measurable (fun x => anisoPerimeter L (blockSection E i x) /
      volume (blockSection E i x)) :=
    (measurable_anisoPerimeter_blockSection hL i hE hb).div (measurable_volume_blockSection hE i)
  have hfin := setLIntegral_div hL i hE hb
  have hne : ∫⁻ x in E, anisoPerimeter L (blockSection E i x) / volume (blockSection E i x) ≠ ∞ :=
    by rw [hfin]; exact hS
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hne, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hne), hfin]

end DeficitIdentity

open DeficitIdentity

theorem integrableOn_sectionDeficit (hd : 1 ≤ d) {L : Set (Block d)}
    (hL : (0 : Block d) ∈ closure L) (i : Fin m) {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E) (hS : slicedPerimeter L i E ≠ ∞) :
    IntegrableOn (fun x => sectionDeficit L E i x) E := by
  have hE' : volume E ≠ ∞ := hb.measure_lt_top.ne
  have h1 := (integrableOn_ratio hL i hE hb hS).1
  have h2 := integrableOn_log i hE hb
  have h3 : IntegrableOn (fun _ : ProdSpace d m => (1 : ℝ)) E := integrableOn_const hE'
  simp_rw [sectionDeficit_eq hd]
  exact ((h1.div_const _).sub h3).add (h2.div_const _)

theorem integral_sectionDeficit (hd : 1 ≤ d) {L : Set (Block d)}
    (hL : (0 : Block d) ∈ closure L) (i : Fin m) {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E) (hS : slicedPerimeter L i E ≠ ∞) :
    ∫ x in E, sectionDeficit L E i x =
      (slicedPerimeter L i E).toReal / d - (volume E).toReal +
        (∫ x in E, Real.log (sectionVolume E i x)) / d := by
  have hE' : volume E ≠ ∞ := hb.measure_lt_top.ne
  obtain ⟨h1, hI⟩ := integrableOn_ratio hL i hE hb hS
  have h2 := integrableOn_log i hE hb
  have h3 : IntegrableOn (fun _ : ProdSpace d m => (1 : ℝ)) E := integrableOn_const hE'
  simp_rw [sectionDeficit_eq hd]
  rw [integral_add (f := fun x => (anisoPerimeter L (blockSection E i x) /
      volume (blockSection E i x)).toReal / d - 1)
      (g := fun x => Real.log (sectionVolume E i x) / d) ((h1.div_const _).sub h3) (h2.div_const _),
    integral_sub (f := fun x => (anisoPerimeter L (blockSection E i x) /
      volume (blockSection E i x)).toReal / d) (g := fun _ => (1 : ℝ)) (h1.div_const _) h3,
    integral_div, integral_div, hI, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

end CubeWulffV2
