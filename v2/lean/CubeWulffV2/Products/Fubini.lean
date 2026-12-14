module

public import CubeWulffV2.Products.Basics

@[expose] public section

/-! Appendix A: Fubini's theorem for sections parallel to a block, equation (46),
in the language of marginal integrals. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

/-- The Lebesgue measure of `(ℝ^d)^m` is a Haar measure (instance search does not
find this by itself for variable `d`, `m`). -/
instance instIsAddHaarMeasureProdSpace :
    (volume : Measure (ProdSpace d m)).IsAddHaarMeasure := by
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure (Block d)))

/-- Tonelli: integrate first in the `i`-th block. -/
theorem lintegral_eq_lmarginal_lintegral_update (i : Fin m) {H : ProdSpace d m → ℝ≥0∞}
    (hH : Measurable H) (x₀ : ProdSpace d m) :
    ∫⁻ x, H x = lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (fun x => ∫⁻ ζ, H (Function.update x i ζ)) x₀ := by
  rw [volume_pi, lintegral_eq_lmarginal_univ x₀]
  have : (Finset.univ : Finset (Fin m)) = {i}ᶜ ∪ {i} := by simp
  rw [this, lmarginal_union _ _ hH disjoint_compl_left, lmarginal_singleton]

/-- Tonelli on a set: integrate first over the section. -/
theorem setLIntegral_eq_lmarginal_section {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) {H : ProdSpace d m → ℝ≥0∞} (hH : Measurable H) (x₀ : ProdSpace d m) :
    ∫⁻ x in E, H x = lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (fun x => ∫⁻ ζ in blockSection E i x, H (Function.update x i ζ)) x₀ := by
  rw [← lintegral_indicator hE, lintegral_eq_lmarginal_lintegral_update i (hH.indicator hE) x₀]
  congr 1
  funext x
  rw [← lintegral_indicator (measurableSet_blockSection hE i x)]
  rfl

/-- First identity of (46): `∫_E g(x̂_i) dx = ∫ g v_i dy`. -/
theorem setLIntegral_eq_lmarginal_mul_volume_section {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (i : Fin m) {g : ProdSpace d m → ℝ≥0∞} (hg : Measurable g)
    (hgi : ∀ x ζ, g (Function.update x i ζ) = g x) (x₀ : ProdSpace d m) :
    ∫⁻ x in E, g x = lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (fun x => g x * volume (blockSection E i x)) x₀ := by
  rw [setLIntegral_eq_lmarginal_section hE i hg x₀]
  congr 1
  funext x
  simp_rw [hgi x]
  exact setLIntegral_const _ _

/-- The marginal `p_i` with values in `ℝ≥0∞` is measurable. -/
theorem measurable_lmarginal_compl_update {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) :
    Measurable (fun ζ : Block d => lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (E.indicator fun _ => (1 : ℝ≥0∞)) (Function.update 0 i ζ)) := by
  exact ((measurable_const.indicator hE).lmarginal _).comp (measurable_update _)

/-- A factor depending only on the `i`-th block is constant for the marginal over the
other blocks. -/
theorem lmarginal_compl_mul_eval (i : Fin m) (c : Block d → ℝ≥0∞) {F : ProdSpace d m → ℝ≥0∞}
    (hF : Measurable F) (y : ProdSpace d m) :
    lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ (fun x => c (x i) * F x) y =
      c (y i) * lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ F y := by
  unfold lmarginal
  have hy : ∀ z : (j : ↥({i}ᶜ : Finset (Fin m))) → Block d,
      Function.updateFinset y ({i}ᶜ : Finset (Fin m)) z i = y i := by
    intro z
    simp [Function.updateFinset_def]
  simp_rw [hy]
  exact lintegral_const_mul _ (hF.comp measurable_updateFinset)

/-- Second identity of (46): `∫_E g(x_i) dx = ∫ g p_i dz`. -/
theorem setLIntegral_comp_eval {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (i : Fin m)
    {g : Block d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in E, g (x i) = ∫⁻ ζ, g ζ * lmarginal (fun _ : Fin m => (volume : Measure (Block d)))
      {i}ᶜ (E.indicator fun _ => (1 : ℝ≥0∞)) (Function.update 0 i ζ) := by
  have hf : Measurable (E.indicator fun x : ProdSpace d m => g (x i)) :=
    (hg.comp (measurable_pi_apply i)).indicator hE
  rw [← lintegral_indicator hE, volume_pi, lintegral_eq_lmarginal_univ 0]
  have : (Finset.univ : Finset (Fin m)) = {i} ∪ {i}ᶜ := by simp
  rw [this, lmarginal_union _ _ hf disjoint_compl_right, lmarginal_singleton]
  refine lintegral_congr fun ζ => ?_
  have h1 : (E.indicator fun x : ProdSpace d m => g (x i)) =
      fun x => g (x i) * E.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [h1, lmarginal_compl_mul_eval i g (measurable_const.indicator hE)]
  simp

theorem lmarginal_compl_update_ne_top {E : Set (ProdSpace d m)} (hb : Bornology.IsBounded E)
    (i : Fin m) (ζ : Block d) :
    lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (E.indicator fun _ => (1 : ℝ≥0∞)) (Function.update 0 i ζ) ≠ ∞ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ne_of_lt (lt_of_le_of_lt (lmarginal_mono (Set.indicator_le_indicator_of_subset hR
    (fun _ => bot_le)) _) ?_)
  unfold lmarginal
  set s : Finset (Fin m) := {i}ᶜ
  calc ∫⁻ z : (j : ↥s) → Block d, (Metric.closedBall (0 : ProdSpace d m) R).indicator
          (fun _ => (1 : ℝ≥0∞)) (Function.updateFinset (Function.update 0 i ζ) s z)
          ∂(Measure.pi fun _ => volume)
      ≤ ∫⁻ z : (j : ↥s) → Block d, (Metric.closedBall (0 : (j : ↥s) → Block d) R).indicator
          (fun _ => (1 : ℝ≥0∞)) z ∂(Measure.pi fun _ => volume) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : Function.updateFinset (Function.update (0 : ProdSpace d m) i ζ) s z ∈
            Metric.closedBall (0 : ProdSpace d m) R
        · have hz' : z ∈ Metric.closedBall (0 : (j : ↥s) → Block d) R := by
            simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢
            have hR0 : 0 ≤ R := (norm_nonneg _).trans hz
            refine (pi_norm_le_iff_of_nonneg hR0).2 fun j => ?_
            have := (pi_norm_le_iff_of_nonneg hR0).1 hz j
            simpa [Function.updateFinset_def, j.2] using this
          simp [hz, hz']
        · simp [hz]
    _ = (Measure.pi fun _ => volume) (Metric.closedBall (0 : (j : ↥s) → Block d) R) :=
        lintegral_indicator_one Metric.isClosed_closedBall.measurableSet
    _ < ∞ := measure_closedBall_lt_top

theorem blockMarginal_nonneg (E : Set (ProdSpace d m)) (i : Fin m) (ζ : Block d) :
    0 ≤ blockMarginal E i ζ := by
  exact ENNReal.toReal_nonneg

theorem measurable_blockMarginal {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (i : Fin m) :
    Measurable (blockMarginal E i) := by
  exact (measurable_lmarginal_compl_update hE i).ennreal_toReal

/-- The mass of the `ℝ≥0∞`-valued marginal on a set `A`. -/
theorem setLIntegral_lmarginal_compl_update {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) {A : Set (Block d)} (hA : MeasurableSet A) :
    ∫⁻ ζ in A, lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (E.indicator fun _ => (1 : ℝ≥0∞)) (Function.update 0 i ζ) =
      volume (E ∩ {x | x i ∈ A}) := by
  have hg : Measurable (A.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hA
  have hB : MeasurableSet {x : ProdSpace d m | x i ∈ A} := hA.preimage (measurable_pi_apply i)
  rw [← lintegral_indicator hA]
  have h1 : ∀ ζ, A.indicator (fun ζ => lmarginal (fun _ : Fin m => (volume : Measure (Block d)))
      {i}ᶜ (E.indicator fun _ => (1 : ℝ≥0∞)) (Function.update 0 i ζ)) ζ =
      A.indicator (fun _ => (1 : ℝ≥0∞)) ζ * lmarginal (fun _ : Fin m =>
        (volume : Measure (Block d))) {i}ᶜ (E.indicator fun _ => (1 : ℝ≥0∞))
        (Function.update 0 i ζ) := by
    intro ζ
    by_cases hζ : ζ ∈ A <;> simp [hζ]
  simp_rw [h1]
  rw [← setLIntegral_comp_eval hE i hg, inter_comm, ← Measure.restrict_apply hB,
    ← lintegral_indicator_one hB]
  rfl

theorem integrable_blockMarginal {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) : Integrable (blockMarginal E i) volume := by
  refine integrable_toReal_of_lintegral_ne_top
    (measurable_lmarginal_compl_update hE i).aemeasurable ?_
  rw [← setLIntegral_univ, setLIntegral_lmarginal_compl_update hE i MeasurableSet.univ]
  exact ne_top_of_le_ne_top hb.measure_lt_top.ne (measure_mono inter_subset_left)

theorem integral_blockMarginal {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) :
    ∫ ζ, blockMarginal E i ζ = (volume E).toReal := by
  unfold blockMarginal
  rw [integral_toReal (measurable_lmarginal_compl_update hE i).aemeasurable
    (ae_of_all _ fun ζ => (lmarginal_compl_update_ne_top hb i ζ).lt_top),
    ← setLIntegral_univ, setLIntegral_lmarginal_compl_update hE i MeasurableSet.univ]
  simp

/-- The mass of the marginal `p_i` on a set `A` is the measure of the points of
`E` whose `i`-th block lies in `A`. -/
theorem setIntegral_blockMarginal {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) {A : Set (Block d)} (hA : MeasurableSet A) :
    ∫ ζ in A, blockMarginal E i ζ = (volume (E ∩ {x | x i ∈ A})).toReal := by
  unfold blockMarginal
  rw [integral_toReal (measurable_lmarginal_compl_update hE i).aemeasurable
    (ae_of_all _ fun ζ => (lmarginal_compl_update_ne_top hb i ζ).lt_top),
    setLIntegral_lmarginal_compl_update hE i hA]

/-- A function independent of the `i`-th block whose marginal over the other blocks
vanishes is zero almost everywhere on any measurable set. -/
theorem ae_restrict_eq_zero_of_lmarginal_eq_zero {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) {φ : ProdSpace d m → ℝ≥0∞} (hφ : Measurable φ)
    (hφi : ∀ x ζ, φ (Function.update x i ζ) = φ x)
    (h0 : lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ φ 0 = 0) :
    ∀ᵐ x ∂volume.restrict E, φ x = 0 := by
  set B : Set (ProdSpace d m) := {x | φ x ≠ 0} with hBdef
  have hB : MeasurableSet B := hφ (measurableSet_singleton 0).compl
  have hBi : ∀ x ζ, B.indicator (fun _ => (1 : ℝ≥0∞)) (Function.update x i ζ) =
      B.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x ζ
    simp [B, Set.indicator_apply, hφi]
  have key : volume (E ∩ B) = 0 := by
    rw [inter_comm, ← Measure.restrict_apply hB, ← lintegral_indicator_one hB]
    rw [show (1 : ProdSpace d m → ℝ≥0∞) = fun _ => 1 from rfl,
      setLIntegral_eq_lmarginal_mul_volume_section hE i (measurable_const.indicator hB) hBi 0]
    refine le_antisymm ?_ bot_le
    have hc := lmarginal_compl_mul_eval i (fun _ => (⊤ : ℝ≥0∞)) hφ 0
    refine (lmarginal_mono (g := fun x => ⊤ * φ x) (fun x => ?_) 0).trans ?_
    · by_cases hx : φ x = 0
      · simp [B, hx]
      · simp [hx]
    · rw [hc, h0, mul_zero]
  rw [ae_restrict_iff' hE, ae_iff]
  refine measure_mono_null (fun x hx => ?_) key
  simp only [mem_ofPred_eq, not_imp] at hx
  exact ⟨hx.1, hx.2⟩

/-- The integral over the section is measurable in the base point. -/
theorem measurable_setLIntegral_blockSection {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) {H : ProdSpace d m → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun x => ∫⁻ ζ in blockSection E i x, H (Function.update x i ζ)) := by
  have h : (fun x => ∫⁻ ζ in blockSection E i x, H (Function.update x i ζ)) =
      lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i} (E.indicator H) := by
    funext x
    rw [lmarginal_singleton, ← lintegral_indicator (measurableSet_blockSection hE i x)]
    rfl
  rw [h]
  exact (hH.indicator hE).lmarginal _

/-- The integral over the section does not depend on the `i`-th block. -/
theorem setLIntegral_blockSection_update (E : Set (ProdSpace d m)) (i : Fin m)
    (H : ProdSpace d m → ℝ≥0∞) (x : ProdSpace d m) (ζ : Block d) :
    ∫⁻ ζ' in blockSection E i (Function.update x i ζ), H (Function.update (Function.update x i ζ) i ζ')
      = ∫⁻ ζ' in blockSection E i x, H (Function.update x i ζ') := by
  simp only [blockSection_update, Function.update_idem]

/-- A null subset of `E` has null sections through almost every point of `E`. -/
theorem ae_restrict_volume_blockSection_inter_eq_zero {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (i : Fin m) {N : Set (ProdSpace d m)} (hN : MeasurableSet N)
    (h : volume (E ∩ N) = 0) :
    ∀ᵐ x ∂volume.restrict E, volume (blockSection (E ∩ N) i x) = 0 := by
  refine ae_restrict_eq_zero_of_lmarginal_eq_zero hE i
    (measurable_volume_blockSection (hE.inter hN) i) (fun x ζ => by rw [blockSection_update]) ?_
  rw [← volume_eq_lmarginal_blockSection (hE.inter hN) i 0]
  exact h

/-- A function integrable on `E` is integrable on the section through almost
every point of `E`. -/
theorem ae_restrict_integrableOn_blockSection {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) {f : ProdSpace d m → ℝ} (hfm : Measurable f) (hf : IntegrableOn f E) :
    ∀ᵐ x ∂volume.restrict E,
      IntegrableOn (fun ζ => f (Function.update x i ζ)) (blockSection E i x) := by
  set G : ProdSpace d m → ℝ≥0∞ := fun x => ∫⁻ ζ in blockSection E i x, ‖f (Function.update x i ζ)‖ₑ
    with hGdef
  have hG : Measurable G := measurable_setLIntegral_blockSection hE i hfm.enorm
  have hGi : ∀ x ζ, G (Function.update x i ζ) = G x := fun x ζ =>
    setLIntegral_blockSection_update E i (fun y => ‖f y‖ₑ) x ζ
  have hGlt : lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ G 0 < ∞ := by
    rw [← setLIntegral_eq_lmarginal_section hE i hfm.enorm 0]
    exact hf.2
  set B : Set (ProdSpace d m) := {x | G x = ∞} with hBdef
  have hB : MeasurableSet B := hG (measurableSet_singleton ∞)
  have hφ : Measurable (B.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hB
  have hφi : ∀ x ζ, B.indicator (fun _ => (1 : ℝ≥0∞)) (Function.update x i ζ) =
      B.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x ζ
    simp [B, Set.indicator_apply, hGi]
  have h0 : lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (B.indicator fun _ => (1 : ℝ≥0∞)) 0 = 0 := by
    have hc := lmarginal_compl_mul_eval i (fun _ => (⊤ : ℝ≥0∞)) hφ 0
    have hle : ⊤ * lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
        (B.indicator fun _ => (1 : ℝ≥0∞)) 0 < ∞ := by
      rw [← hc]
      refine lt_of_le_of_lt (lmarginal_mono (fun x => ?_) 0) hGlt
      by_cases hx : G x = ∞
      · simp [B, hx]
      · simp [B, hx]
    by_contra hne
    rw [ENNReal.top_mul hne] at hle
    exact lt_irrefl _ hle
  filter_upwards [ae_restrict_eq_zero_of_lmarginal_eq_zero hE i hφ hφi h0] with x hx
  have hGx : G x < ∞ := by
    rw [lt_top_iff_ne_top]
    intro hGx
    simp [B, hGx] at hx
  exact ⟨(hfm.comp (measurable_update x)).aestronglyMeasurable, hGx⟩

/-- Averaging on the sections preserves the integral (`ℝ≥0∞` version, for the
positive part of a real function). -/
theorem setLIntegral_div_volume_section {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) {g : ProdSpace d m → ℝ} (hg : Measurable g) :
    ∫⁻ x in E, (∫⁻ ζ in blockSection E i x, ENNReal.ofReal (g (Function.update x i ζ))) /
        volume (blockSection E i x) = ∫⁻ x in E, ENNReal.ofReal (g x) := by
  have hF := measurable_setLIntegral_blockSection hE i hg.ennreal_ofReal
  rw [setLIntegral_eq_lmarginal_mul_volume_section hE i
      (g := fun x => (∫⁻ ζ in blockSection E i x, ENNReal.ofReal (g (Function.update x i ζ))) /
        volume (blockSection E i x))
      (hF.div (measurable_volume_blockSection hE i)) (fun x ζ => by
        rw [setLIntegral_blockSection_update E i (fun y => ENNReal.ofReal (g y)) x ζ,
          blockSection_update]) 0,
    setLIntegral_eq_lmarginal_section hE i hg.ennreal_ofReal 0]
  congr 1
  funext x
  by_cases hv : volume (blockSection E i x) = 0
  · rw [setLIntegral_measure_zero _ _ hv, hv]
    simp
  · exact ENNReal.div_mul_cancel hv (volume_blockSection_ne_top hb i x)

/-- The integral over a bounded set `E` of the averages on the sections is the
integral over `E`. -/
theorem setIntegral_sectionAverage {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) {f : ProdSpace d m → ℝ} (hfm : Measurable f)
    (hf : IntegrableOn f E) :
    IntegrableOn (fun x => (sectionVolume E i x)⁻¹ *
        ∫ ζ in blockSection E i x, f (Function.update x i ζ)) E ∧
      ∫ x in E, (sectionVolume E i x)⁻¹ * ∫ ζ in blockSection E i x, f (Function.update x i ζ) =
        ∫ x in E, f x := by
  set hp : ProdSpace d m → ℝ≥0∞ := fun x =>
    (∫⁻ ζ in blockSection E i x, ENNReal.ofReal (f (Function.update x i ζ))) /
      volume (blockSection E i x) with hpdef
  set hn : ProdSpace d m → ℝ≥0∞ := fun x =>
    (∫⁻ ζ in blockSection E i x, ENNReal.ofReal (-f (Function.update x i ζ))) /
      volume (blockSection E i x) with hndef
  have hpm : Measurable hp := (measurable_setLIntegral_blockSection hE i
    hfm.ennreal_ofReal).div (measurable_volume_blockSection hE i)
  have hnm : Measurable hn := (measurable_setLIntegral_blockSection hE i
    hfm.neg.ennreal_ofReal).div (measurable_volume_blockSection hE i)
  have Lp : ∫⁻ x in E, hp x = ∫⁻ x in E, ENNReal.ofReal (f x) :=
    setLIntegral_div_volume_section hE hb i hfm
  have Ln : ∫⁻ x in E, hn x = ∫⁻ x in E, ENNReal.ofReal (-f x) :=
    setLIntegral_div_volume_section hE hb i (g := fun x => -f x) hfm.neg
  have Lp' : ∫⁻ x in E, hp x ≠ ∞ := by rw [Lp]; exact hf.lintegral_lt_top.ne
  have Ln' : ∫⁻ x in E, hn x ≠ ∞ := by rw [Ln]; exact hf.neg.lintegral_lt_top.ne
  have Ip : IntegrableOn (fun x => (hp x).toReal) E :=
    integrable_toReal_of_lintegral_ne_top hpm.aemeasurable Lp'
  have In : IntegrableOn (fun x => (hn x).toReal) E :=
    integrable_toReal_of_lintegral_ne_top hnm.aemeasurable Ln'
  have heq : (fun x => (hp x).toReal - (hn x).toReal) =ᵐ[volume.restrict E]
      fun x => (sectionVolume E i x)⁻¹ *
        ∫ ζ in blockSection E i x, f (Function.update x i ζ) := by
    filter_upwards [ae_restrict_integrableOn_blockSection hE i hfm hf] with x hx
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hx]
    simp only [hp, hn, ENNReal.toReal_div, sectionVolume]
    ring
  refine ⟨(Ip.sub In).congr heq, ?_⟩
  rw [← integral_congr_ae heq, integral_sub Ip In,
    integral_toReal hpm.aemeasurable (ae_lt_top hpm Lp'),
    integral_toReal hnm.aemeasurable (ae_lt_top hnm Ln'), Lp, Ln,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

end CubeWulffV2
