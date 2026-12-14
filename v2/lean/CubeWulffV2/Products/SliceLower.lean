module

public import CubeWulffV2.Products.NormingFamily
public import CubeWulffV2.Products.Fubini
public import CubeWulffV2.Products.BlockSplit
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! The inequality `≥` in the slicing identity (49): near-optimal fields on the
sections are glued along the other variables. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

namespace SliceLower

section General


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

theorem exists_compact_open_approx (ν : Measure X) [IsFiniteMeasure ν] {g : X → ℝ}
    (hg : Integrable g ν) {Y : Set X} (hY : MeasurableSet Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ C U : Set X, IsCompact C ∧ C ⊆ Y ∧ IsOpen U ∧ C ⊆ U ∧
      ∀ ψ : X → ℝ, Measurable ψ → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) → (∀ x ∈ C, ψ x = 1) →
        (∀ x, ψ x ≠ 0 → x ∈ U) → ∫ x in Y, g x ∂ν - ε ≤ ∫ x, ψ x * g x ∂ν := by
  set ρ := ν.withDensity (fun x => ‖g x‖ₑ) with hρ
  have hfin : ∫⁻ x, ‖g x‖ₑ ∂ν ≠ ∞ := hg.2.ne
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity hfin
  have hδ : ENNReal.ofReal (ε / 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  obtain ⟨C, hCY, hC, hYC⟩ := hY.exists_isCompact_sdiff_lt (measure_ne_top ρ Y) hδ
  obtain ⟨U, hCU, hU, -, hUC⟩ :=
    hC.measurableSet.exists_isOpen_sdiff_lt (measure_ne_top ρ C) hδ
  refine ⟨C, U, hC, hCY, hU, hCU, fun ψ hψm hψ01 hψC hψU => ?_⟩
  have hψg : Integrable (fun x => ψ x * g x) ν :=
    hg.bdd_mul hψm.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hψ01 x])
  have hYg : Integrable (Y.indicator g) ν := hg.indicator hY
  have hm1 : MeasurableSet (U \ C) := hU.measurableSet.diff hC.measurableSet
  have hm2 : MeasurableSet (Y \ C) := hY.diff hC.measurableSet
  have hpt : ∀ x, ENNReal.ofReal ‖ψ x * g x - Y.indicator g x‖ ≤
      (U \ C).indicator (fun x => ‖g x‖ₑ) x + (Y \ C).indicator (fun x => ‖g x‖ₑ) x := by
    intro x
    rw [ofReal_norm]
    by_cases hxC : x ∈ C
    · simp [hψC x hxC, hCY hxC]
    by_cases hxY : x ∈ Y
    · have h1 : ‖ψ x * g x - Y.indicator g x‖ₑ ≤ ‖g x‖ₑ := by
        rw [indicator_of_mem hxY, ← sub_one_mul, enorm_mul]
        refine mul_le_of_le_one_left (by simp) ?_
        rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_one, abs_le]
        constructor <;> linarith [hψ01 x]
      refine h1.trans (le_trans (le_of_eq ?_) le_add_self)
      rw [indicator_of_mem (mem_sdiff_of_mem hxY hxC)]
    · rw [indicator_of_notMem hxY, sub_zero]
      by_cases hψx : ψ x = 0
      · simp [hψx]
      · have hxU := hψU x hψx
        rw [indicator_of_mem (mem_sdiff_of_mem hxU hxC), enorm_mul]
        refine le_trans ?_ le_self_add
        refine mul_le_of_le_one_left (by simp) ?_
        rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_one, abs_le]
        constructor <;> linarith [hψ01 x]
  have hlint : ∫⁻ x, ENNReal.ofReal ‖ψ x * g x - Y.indicator g x‖ ∂ν < ENNReal.ofReal ε := by
    calc ∫⁻ x, ENNReal.ofReal ‖ψ x * g x - Y.indicator g x‖ ∂ν
        ≤ ∫⁻ x, ((U \ C).indicator (fun x => ‖g x‖ₑ) x +
            (Y \ C).indicator (fun x => ‖g x‖ₑ) x) ∂ν := lintegral_mono hpt
      _ = ρ (U \ C) + ρ (Y \ C) := by
        rw [lintegral_add_left' (hg.1.enorm.indicator hm1), lintegral_indicator hm1,
          lintegral_indicator hm2, hρ, withDensity_apply _ hm1, withDensity_apply _ hm2]
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hUC hYC
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add] <;> [ring_nf; linarith; linarith]
  have hnorm := norm_integral_le_lintegral_norm (μ := ν) (fun x => ψ x * g x - Y.indicator g x)
  have hlt : (∫⁻ x, ENNReal.ofReal ‖ψ x * g x - Y.indicator g x‖ ∂ν).toReal < ε :=
    ENNReal.toReal_lt_of_lt_ofReal hlint
  rw [integral_sub hψg hYg, integral_indicator hY, Real.norm_eq_abs] at hnorm
  have := neg_abs_le (∫ x, ψ x * g x ∂ν - ∫ x in Y, g x ∂ν)
  linarith

theorem exists_smooth_approx (ν : Measure X) [IsFiniteMeasure ν] (M : ℕ) (Y : ℕ → Set X)
    (hY : ∀ k, MeasurableSet (Y k))
    (hdisj : ∀ k < M, ∀ j < M, k ≠ j → Disjoint (Y k) (Y j)) (g : ℕ → X → ℝ)
    (hg : ∀ k, Integrable (g k) ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℕ → X → ℝ, (∀ k, ContDiff ℝ 1 (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) ∧
      (∀ k x, 0 ≤ ψ k x) ∧ (∀ x, ∑ k ∈ Finset.range M, ψ k x ≤ 1) ∧
      ∀ k, ∫ x in Y k, g k x ∂ν - ε ≤ ∫ x, ψ k x * g k x ∂ν := by
  choose C U hC hCY hU hCU happrox using fun k => exists_compact_open_approx ν (hg k) (hY k) hε
  have hsep : ∀ k j, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ C k ⊆ A ∧ C j ⊆ B ∧
      (k < M → j < M → k ≠ j → Disjoint A B) := by
    intro k j
    by_cases h : k < M ∧ j < M ∧ k ≠ j
    · obtain ⟨A, B, hA, hB, hkA, hjB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact (hC k) (hC j)
        ((hdisj k h.1 j h.2.1 h.2.2).mono (hCY k) (hCY j))
      exact ⟨A, B, hA, hB, hkA, hjB, fun _ _ _ => hAB⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose A B hA hB hCA hCB hAB using hsep
  choose O hO hCO hOc using fun k => exists_isOpen_superset_and_isCompact_closure (hC k)
  set W : ℕ → Set X := fun k => U k ∩ (⋂ j ∈ Finset.range M, (A k j ∩ B j k)) ∩ O k with hWdef
  have hW : ∀ k, IsOpen (W k) := fun k =>
    ((hU k).inter (isOpen_biInter_finset fun j _ => (hA k j).inter (hB j k))).inter (hO k)
  have hCW : ∀ k, C k ⊆ W k := fun k =>
    subset_inter (subset_inter (hCU k) (subset_iInter₂ fun j _ =>
      subset_inter (hCA k j) (hCB j k))) (hCO k)
  have hWdisj : ∀ k < M, ∀ j < M, k ≠ j → Disjoint (W k) (W j) := by
    intro k hk j hj hkj
    refine (hAB k j hk hj hkj).mono (fun x hx => ?_) (fun x hx => ?_)
    · have := hx.1.2
      simp only [mem_iInter] at this
      exact (this j (Finset.mem_range.2 hj)).1
    · have := hx.1.2
      simp only [mem_iInter] at this
      exact (this k (Finset.mem_range.2 hk)).2
  choose ψ hψd hψr hψs hψ1 using fun k =>
    exists_contDiff_support_eq_eq_one_iff (n := 1) (hW k) (hC k).isClosed (hCW k)
  have hψ01 : ∀ k x, 0 ≤ ψ k x ∧ ψ k x ≤ 1 := fun k x => hψr k ⟨x, rfl⟩
  have hψW : ∀ k x, ψ k x ≠ 0 → x ∈ W k := fun k x hx => by
    rw [← hψs k]; exact hx
  refine ⟨ψ, fun k => by exact_mod_cast hψd k, fun k => ?_, fun k x => (hψ01 k x).1, fun x => ?_,
    fun k => happrox k (ψ k) (hψd k).continuous.measurable (hψ01 k)
      (fun x hx => ((hψ1 k x).1 hx)) (fun x hx => (hψW k x hx).1.1)⟩
  · refine (hOc k).of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx
    exact (hψW k x hx).2
  · by_cases h : ∃ k ∈ Finset.range M, ψ k x ≠ 0
    · obtain ⟨k, hk, hkx⟩ := h
      rw [Finset.sum_eq_single k]
      · exact (hψ01 k x).2
      · intro j hj hjk
        by_contra hjx
        exact (hWdisj j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk) hjk).ne_of_mem
          (hψW j x hjx) (hψW k x hkx) rfl
      · intro hk'; exact absurd hk hk'
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact zero_le_one

end General


/-- The integral of `h` on the section through `x`. -/
noncomputable def secInt (E : Set (ProdSpace d m)) (i : Fin m) (h : Block d → ℝ)
    (x : ProdSpace d m) : ℝ :=
  ∫ ζ in blockSection E i x, h ζ

theorem secInt_update (E : Set (ProdSpace d m)) (i : Fin m) (h : Block d → ℝ)
    (x : ProdSpace d m) (ζ : Block d) :
    secInt E i h (Function.update x i ζ) = secInt E i h x := by
  simp only [secInt, blockSection_update]

theorem measurable_setLIntegral_ofReal {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) {h : Block d → ℝ} (hh : Measurable h) :
    Measurable (fun x => ∫⁻ ζ in blockSection E i x, ENNReal.ofReal (h ζ)) := by
  have hH : Measurable (fun y : ProdSpace d m => ENNReal.ofReal (h (y i))) :=
    ENNReal.measurable_ofReal.comp (hh.comp (measurable_pi_apply i))
  have := measurable_setLIntegral_blockSection hE i hH
  simpa only [Function.update_self] using this

theorem measurable_secInt {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (i : Fin m)
    {h : Block d → ℝ} (hh : Measurable h) (hint : Integrable h) :
    Measurable (secInt E i h) := by
  have heq : secInt E i h = fun x =>
      (∫⁻ ζ in blockSection E i x, ENNReal.ofReal (h ζ)).toReal -
        (∫⁻ ζ in blockSection E i x, ENNReal.ofReal (-h ζ)).toReal := by
    funext x
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint.integrableOn
  rw [heq]
  exact (measurable_setLIntegral_ofReal hE i hh).ennreal_toReal.sub
    (measurable_setLIntegral_ofReal hE i hh.neg).ennreal_toReal

theorem abs_secInt_le {E : Set (ProdSpace d m)} (hb : Bornology.IsBounded E) (i : Fin m)
    {h : Block d → ℝ} {c : ℝ} (hc : ∀ ζ, |h ζ| ≤ c) (x : ProdSpace d m) :
    |secInt E i h x| ≤ c * sectionVolume E i x := by
  have := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (f := h) (C := c)
    (volume_blockSection_ne_top hb i x).lt_top (ae_of_all _ fun ζ => hc ζ)
  exact this

theorem anisoPerimeter_blockSection_eq_iSup {L : Set (Block d)} {η : ℕ → Block d → Block d}
    (hnorm : ∀ F : Set (Block d), volume F ≠ ∞ →
        anisoPerimeter L F = ⨆ k, ENNReal.ofReal (∫ ζ in F, divergence (η k) ζ))
    (i : Fin m) {E : Set (ProdSpace d m)} (hb : Bornology.IsBounded E) (x : ProdSpace d m) :
    anisoPerimeter L (blockSection E i x) =
      ⨆ k, ENNReal.ofReal (secInt E i (divergence (η k)) x) :=
  hnorm _ (volume_blockSection_ne_top hb i x)

theorem lmarginal_eq_setLIntegral_div {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) {φ : ProdSpace d m → ℝ≥0∞} (hφ : Measurable φ)
    (hφi : ∀ x ζ, φ (Function.update x i ζ) = φ x)
    (hφ0 : ∀ x, volume (blockSection E i x) = 0 → φ x = 0) :
    lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ φ 0 =
      ∫⁻ x in E, φ x / volume (blockSection E i x) := by
  rw [setLIntegral_eq_lmarginal_mul_volume_section hE i
    (g := fun x => φ x / volume (blockSection E i x))
    (hφ.div (measurable_volume_blockSection hE i)) (fun x ζ => by
      simp only [hφi, blockSection_update]) 0]
  congr 1
  funext x
  by_cases h0 : volume (blockSection E i x) = 0
  · simp [h0, hφ0 x h0]
  · exact (ENNReal.div_mul_cancel h0 (volume_blockSection_ne_top hb i x)).symm

/-- Fubini for a weight independent of the `i`-th block. -/
theorem setIntegral_mul_eval {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) {θ : ProdSpace d m → ℝ} (hθ : Continuous θ)
    {B : ℝ} (hθB : ∀ x, |θ x| ≤ B) (hθi : ∀ x ζ, θ (Function.update x i ζ) = θ x)
    {h : Block d → ℝ} (hh : Continuous h) {c : ℝ} (hhc : ∀ ζ, |h ζ| ≤ c) :
    IntegrableOn (fun x => θ x * h (x i)) E ∧
    ∫ x in E, θ x * h (x i) = ∫ x in E, θ x * (secInt E i h x / sectionVolume E i x) := by
  have hfm : Measurable (fun x : ProdSpace d m => θ x * h (x i)) :=
    hθ.measurable.mul (hh.measurable.comp (measurable_pi_apply i))
  have hf : IntegrableOn (fun x => θ x * h (x i)) E :=
    Measure.integrableOn_of_bounded hb.measure_lt_top.ne hfm.aestronglyMeasurable (M := B * c)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hθB x) (hhc _) (abs_nonneg _) ((abs_nonneg _).trans (hθB x)))
  refine ⟨hf, ?_⟩
  rw [← (setIntegral_sectionAverage hE hb i hfm hf).2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hθi, Function.update_self]
  rw [integral_const_mul, secInt]
  ring

theorem divergence_sum_smul {s : Finset ℕ} {c : ℕ → ℝ} {η : ℕ → Block d → Block d}
    {z : Block d} (hη : ∀ k ∈ s, DifferentiableAt ℝ (η k) z) :
    divergence (fun ζ => ∑ k ∈ s, c k • η k ζ) z = ∑ k ∈ s, c k * divergence (η k) z := by
  have hd : HasFDerivAt (fun ζ => ∑ k ∈ s, c k • η k ζ) (∑ k ∈ s, c k • fderiv ℝ (η k) z) z :=
    HasFDerivAt.fun_sum fun k hk => ((hη k hk).hasFDerivAt).const_smul (c k)
  rw [divergence, hd.fderiv]
  simp [divergence, map_sum, map_smul]

theorem blockDivergence_sum_smul (i : Fin m) {s : Finset ℕ} {θ : ℕ → ProdSpace d m → ℝ}
    (hθi : ∀ k x ζ, θ k (Function.update x i ζ) = θ k x) {η : ℕ → Block d → Block d}
    (hη : ∀ k, Differentiable ℝ (η k)) (x : ProdSpace d m) :
    blockDivergence i (fun y => ∑ k ∈ s, θ k y • η k (y i)) x =
      ∑ k ∈ s, θ k x * divergence (η k) (x i) := by
  rw [blockDivergence]
  simp only [hθi, Function.update_self]
  exact divergence_sum_smul fun k _ => (hη k) _

theorem sum_smul_mem_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V] {s : Set V}
    (hs : Convex ℝ s) (h0 : (0 : V) ∈ s) {t : Finset ℕ} {w : ℕ → ℝ} {z : ℕ → V}
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k ∈ t, w k ≤ 1) (hz : ∀ k, z k ∈ s) :
    ∑ k ∈ t, w k • z k ∈ s := by
  set W := ∑ k ∈ t, w k with hW
  rcases (Finset.sum_nonneg fun k _ => hw k : 0 ≤ W).eq_or_lt with hW0 | hW0
  · have : ∀ k ∈ t, w k = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hw k).1 hW0.symm
    rw [Finset.sum_eq_zero fun k hk => by rw [this k hk, zero_smul]]
    exact h0
  · have hmem : ∑ k ∈ t, (w k / W) • z k ∈ s :=
      hs.sum_mem (fun k _ => div_nonneg (hw k) hW0.le)
        (by rw [← Finset.sum_div, div_self hW0.ne']) fun k _ => hz k
    have := hs.smul_mem_of_zero_mem h0 hmem ⟨hW0.le, hw1⟩
    rw [Finset.smul_sum] at this
    convert this using 2 with k
    rw [smul_smul, mul_div_cancel₀ _ hW0.ne']

theorem contDiff_update_zero (i : Fin m) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ProdSpace d m => Function.update x i 0) := by
  rw [contDiff_pi]
  intro j
  dsimp [Function.update]
  split_ifs with h
  · exact contDiff_const
  · exact contDiff_apply ℝ (Block d) j

theorem isBlockTestField_glue {L : Set (Block d)} (hL : IsWulffShape L) (i : Fin m) (M : ℕ)
    {ψ : ℕ → ProdSpace d m → ℝ} (hψd : ∀ k, ContDiff ℝ 1 (ψ k))
    (hψc : ∀ k, HasCompactSupport (ψ k)) (hψ0 : ∀ k x, 0 ≤ ψ k x)
    (hψ1 : ∀ x, ∑ k ∈ Finset.range M, ψ k x ≤ 1) {η : ℕ → Block d → Block d}
    (hη : ∀ k, IsTestField L (η k)) :
    IsBlockTestField L
      (fun x => ∑ k ∈ Finset.range M, ψ k (Function.update x i 0) • η k (x i)) where
  contDiff := ContDiff.sum fun k _ => ((hψd k).comp (contDiff_update_zero i)).smul
    ((hη k).contDiff.comp (contDiff_apply ℝ (Block d) i))
  hasCompactSupport := by
    have hK : IsCompact ((fun p : ProdSpace d m × Block d => Function.update p.1 i p.2) ''
        ((⋃ k ∈ Finset.range M, tsupport (ψ k)) ×ˢ (⋃ k ∈ Finset.range M, tsupport (η k)))) :=
      ((Finset.isCompact_biUnion _ fun k _ => hψc k).prod
        (Finset.isCompact_biUnion _ fun k _ => (hη k).hasCompactSupport)).image
        (continuous_fst.update i continuous_snd)
    refine HasCompactSupport.intro hK fun x hx => ?_
    by_contra hne
    apply hx
    obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [smul_ne_zero_iff] at hk'
    refine ⟨(Function.update x i 0, x i), ⟨?_, ?_⟩, ?_⟩
    · exact mem_biUnion hk (subset_tsupport _ hk'.1)
    · exact mem_biUnion hk (subset_tsupport _ hk'.2)
    · simp
  mem_closure x := sum_smul_mem_of_convex hL.convex_closure hL.zero_mem_closure
    (fun k => hψ0 k _) (hψ1 _) (fun k => (hη k).mem_closure _)

end SliceLower

theorem measurable_anisoPerimeter_blockSection {L : Set (Block d)}
    (hL : (0 : Block d) ∈ closure L) (i : Fin m) {E : Set (ProdSpace d m)}
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E) :
    Measurable (fun x => anisoPerimeter L (blockSection E i x)) := by
  obtain ⟨η, hη, hnorm⟩ := exists_countable_norming_family hL
  simp_rw [SliceLower.anisoPerimeter_blockSection_eq_iSup hnorm i hb]
  exact Measurable.iSup fun k => ENNReal.measurable_ofReal.comp
    (SliceLower.measurable_secInt hE i (continuous_divergence (hη k).contDiff).measurable
      (integrable_divergence (hη k).contDiff (hη k).hasCompactSupport))

open SliceLower in
theorem slicedPerimeter_le_blockPerimeter {L : Set (Block d)} (hL : IsWulffShape L) (i : Fin m)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E) :
    slicedPerimeter L i E ≤ blockPerimeter L i E := by
  classical
  obtain ⟨η, hη, hnorm⟩ := exists_countable_norming_family hL.zero_mem_closure
  set π : ProdSpace d m → ProdSpace d m := fun x => Function.update x i 0 with hπdef
  have hπc : Continuous π := (contDiff_update_zero i (n := 0)).continuous
  have hπi : ∀ x ζ, π (Function.update x i ζ) = π x := fun x ζ => by simp [π]
  set g : ℕ → ProdSpace d m → ℝ := fun k x =>
    secInt E i (divergence (η k)) x / sectionVolume E i x with hgdef
  have hdc : ∀ k, Continuous (divergence (η k)) := fun k => continuous_divergence (hη k).contDiff
  have hdi : ∀ k, Integrable (divergence (η k)) := fun k =>
    integrable_divergence (hη k).contDiff (hη k).hasCompactSupport
  have hdb : ∀ k, ∃ c, ∀ ζ, |divergence (η k) ζ| ≤ c := fun k =>
    (hdc k).bounded_above_of_compact_support (hasCompactSupport_divergence (hη k).hasCompactSupport)
  choose c hc using hdb
  have hc0 : ∀ k, 0 ≤ c k := fun k => (abs_nonneg _).trans (hc k 0)
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (measurable_secInt hE i (hdc k).measurable (hdi k)).div
      (measurable_volume_blockSection hE i).ennreal_toReal
  have hgi : ∀ k x ζ, g k (Function.update x i ζ) = g k x := fun k x ζ => by
    simp only [g, secInt_update, sectionVolume, blockSection_update]
  have hgπ : ∀ k x, g k (π x) = g k x := fun k x => hgi k x 0
  have hgb : ∀ k x, |g k x| ≤ c k := by
    intro k x
    simp only [g, abs_div]
    have hsv : 0 ≤ sectionVolume E i x := ENNReal.toReal_nonneg
    rcases hsv.eq_or_lt with h0 | h0
    · rw [← h0]; simp [hc0 k]
    · rw [abs_of_pos h0, div_le_iff₀ h0]; exact abs_secInt_le hb i (hc k) x
  have hS : slicedPerimeter L i E = ∫⁻ x in E, ⨆ k, ENNReal.ofReal (g k x) := by
    unfold slicedPerimeter
    rw [lmarginal_eq_setLIntegral_div hE hb i
      (measurable_anisoPerimeter_blockSection hL.zero_mem_closure i hE hb)
      (fun x ζ => by rw [blockSection_update]) (fun x h0 => anisoPerimeter_of_volume_eq_zero h0)]
    refine lintegral_congr fun x => ?_
    rw [anisoPerimeter_blockSection_eq_iSup hnorm i hb, ENNReal.iSup_div]
    refine iSup_congr fun k => ?_
    by_cases h0 : volume (blockSection E i x) = 0
    · have h1 : secInt E i (divergence (η k)) x = 0 := by
        simp [secInt, Measure.restrict_eq_zero.2 h0]
      simp [g, h1, h0]
    · have hne := volume_blockSection_ne_top hb i x
      have hpos : 0 < sectionVolume E i x := ENNReal.toReal_pos h0 hne
      simp only [g]
      rw [ENNReal.ofReal_div_of_pos hpos, sectionVolume, ENNReal.ofReal_toReal hne]
  set T : ℕ → ProdSpace d m → ℝ≥0∞ := fun M x => ⨆ k, ⨆ (_ : k < M), ENNReal.ofReal (g k x)
    with hTdef
  have hTm : ∀ M, Measurable (T M) := fun M =>
    Measurable.iSup fun k => Measurable.iSup_Prop _ (hgm k).ennreal_ofReal
  have hTmono : Monotone T := fun M N hMN x =>
    biSup_mono fun k hk => lt_of_lt_of_le hk hMN
  have hTsup : (fun x => ⨆ k, ENNReal.ofReal (g k x)) = fun x => ⨆ M, T M x := by
    funext x
    refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun M => iSup₂_le fun k _ =>
      le_iSup (fun j => ENNReal.ofReal (g j x)) k)
    exact le_iSup_of_le (k + 1) (le_iSup₂_of_le (f := fun j (_ : j < k + 1) =>
      ENNReal.ofReal (g j x)) k (Nat.lt_succ_self k) le_rfl)
  rw [hS, hTsup, lintegral_iSup hTm hTmono]
  refine iSup_le fun M => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set Y : ℕ → Set (ProdSpace d m) := fun k => {x | k < M ∧ 0 ≤ g k x ∧
    (∀ j < M, g j x ≤ g k x) ∧ ∀ j < k, g j x < g k x} with hYdef
  have hYm : ∀ k, MeasurableSet (Y k) := by
    intro k
    have : Y k = {x | k < M} ∩ {x | 0 ≤ g k x} ∩ (⋂ j ∈ Finset.range M, {x | g j x ≤ g k x}) ∩
        ⋂ j ∈ Finset.range k, {x | g j x < g k x} := by
      ext x
      simp [Y, and_assoc]
    rw [this]
    refine ((MeasurableSet.const _).inter (measurableSet_le measurable_const (hgm k))).inter
      (Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hgm j) (hgm k)) |>.inter
      (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (hgm j) (hgm k))
  have hYdisj : ∀ k < M, ∀ j < M, k ≠ j → Disjoint (Y k) (Y j) := by
    intro k hk j hj hkj
    refine Set.disjoint_left.2 fun x hxk hxj => ?_
    rcases lt_or_gt_of_ne hkj with h | h
    · linarith [hxj.2.2.2 k h, hxk.2.2.1 j hj]
    · linarith [hxk.2.2.2 j h, hxj.2.2.1 k hk]
  have hYπ : ∀ k x, π x ∈ Y k ↔ x ∈ Y k := fun k x => by simp only [Y, mem_ofPred_eq, hgπ]
  have hTY : ∀ x, T M x ≤
      ∑ k ∈ Finset.range M, (Y k).indicator (fun x => ENNReal.ofReal (g k x)) x := by
    intro x
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simp [T]
    have hex : ∃ k, k < M ∧ ∀ j < M, g j x ≤ g k x := by
      obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (Finset.range M) (fun j => g j x)
        ⟨0, Finset.mem_range.2 hM⟩
      exact ⟨k, Finset.mem_range.1 hk, fun j hj => hkmax j (Finset.mem_range.2 hj)⟩
    set k := Nat.find hex with hkdef
    have hk : k < M ∧ ∀ j < M, g j x ≤ g k x := Nat.find_spec hex
    have hTk : T M x ≤ ENNReal.ofReal (g k x) :=
      iSup₂_le fun j hj => ENNReal.ofReal_le_ofReal (hk.2 j hj)
    refine hTk.trans ?_
    by_cases hg0 : 0 ≤ g k x
    · have hxY : x ∈ Y k := by
        refine ⟨hk.1, hg0, hk.2, fun j hj => ?_⟩
        have hnot := Nat.find_min hex hj
        have hjM : j < M := hj.trans hk.1
        simp only [not_and, not_forall, not_le] at hnot
        obtain ⟨l, hl, hjl⟩ := hnot hjM
        exact lt_of_lt_of_le hjl (hk.2 l hl)
      calc ENNReal.ofReal (g k x) = (Y k).indicator (fun x => ENNReal.ofReal (g k x)) x := by
            rw [indicator_of_mem hxY]
        _ ≤ ∑ k ∈ Finset.range M, (Y k).indicator (fun x => ENNReal.ofReal (g k x)) x :=
            Finset.single_le_sum (f := fun k => (Y k).indicator (fun x => ENNReal.ofReal (g k x)) x)
              (fun _ _ => zero_le) (Finset.mem_range.2 hk.1)
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hg0)]
      exact zero_le
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set ν : Measure (ProdSpace d m) := Measure.map π (volume.restrict E) with hνdef
  have hgν : ∀ k, Integrable (g k) ν := fun k =>
    Integrable.of_bound (hgm k).aestronglyMeasurable (c k) (ae_of_all _ (hgb k))
  set ε' : ℝ := (ε : ℝ) / (M + 1) with hε'def
  have hε' : 0 < ε' := div_pos (by exact_mod_cast hε) (by positivity)
  obtain ⟨ψ, hψd, hψc, hψ0, hψ1, hψa⟩ := exists_smooth_approx ν M Y hYm hYdisj g hgν hε'
  set ξ : ProdSpace d m → Block d := fun x =>
    ∑ k ∈ Finset.range M, ψ k (π x) • η k (x i) with hξdef
  have hξ : IsBlockTestField L ξ := isBlockTestField_glue hL i M hψd hψc hψ0 hψ1 hη
  have hψb : ∀ k, ∃ B, ∀ x, |ψ k x| ≤ B := fun k =>
    (hψd k).continuous.bounded_above_of_compact_support (hψc k)
  choose B hB using hψb
  have hθ : ∀ k, IntegrableOn (fun x => ψ k (π x) * divergence (η k) (x i)) E ∧
      ∫ x in E, ψ k (π x) * divergence (η k) (x i) = ∫ x in E, ψ k (π x) * g k x := fun k =>
    setIntegral_mul_eval hE hb i ((hψd k).continuous.comp hπc) (fun x => hB k (π x))
      (fun x ζ => congrArg (ψ k) (hπi x ζ)) (hdc k) (hc k)
  have hdiv : ∫ x in E, blockDivergence i ξ x =
      ∑ k ∈ Finset.range M, ∫ x in E, ψ k (π x) * g k x := by
    have h1 : ∀ x, blockDivergence i ξ x =
        ∑ k ∈ Finset.range M, ψ k (π x) * divergence (η k) (x i) :=
      blockDivergence_sum_smul i (θ := fun k x => ψ k (π x))
        (fun k x ζ => congrArg (ψ k) (hπi x ζ))
        (fun k => (hη k).contDiff.differentiable one_ne_zero)
    simp_rw [h1]
    rw [integral_finsetSum _ fun k _ => (hθ k).1]
    exact Finset.sum_congr rfl fun k _ => (hθ k).2
  have happ : ∀ k, (∫ x in E, (Y k).indicator (g k) x) - ε' ≤ ∫ x in E, ψ k (π x) * g k x := by
    intro k
    have h1 : ∫ x in Y k, g k x ∂ν = ∫ x in E, (Y k).indicator (g k) x := by
      rw [← integral_indicator (hYm k), hνdef, integral_map hπc.measurable.aemeasurable
        ((hgm k).indicator (hYm k)).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Y k
      · rw [indicator_of_mem hx, indicator_of_mem ((hYπ k x).2 hx), hgπ]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hYπ k x).1 hx)]
    have h2 : ∫ x, ψ k x * g k x ∂ν = ∫ x in E, ψ k (π x) * g k x := by
      rw [hνdef, integral_map (f := fun x => ψ k x * g k x) hπc.measurable.aemeasurable
        ((hψd k).continuous.measurable.mul (hgm k)).aestronglyMeasurable]
      simp_rw [hgπ]
    have := hψa k
    rw [h1, h2] at this
    exact this
  have hint : ∀ k, IntegrableOn ((Y k).indicator (g k)) E := fun k =>
    Measure.integrableOn_of_bounded hb.measure_lt_top.ne
      ((hgm k).indicator (hYm k)).aestronglyMeasurable (M := c k)
      (ae_of_all _ fun x => (norm_indicator_le_norm_self _ _).trans (hgb k x))
  have hnn : ∀ k, 0 ≤ᵐ[volume.restrict E] (Y k).indicator (g k) := fun k =>
    ae_of_all _ fun x => indicator_nonneg (fun x hx => hx.2.1) x
  have hMε : (M : ℝ) * ε' ≤ ε := by
    rw [hε'def, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [NNReal.coe_nonneg ε]
  calc ∫⁻ x in E, T M x
      ≤ ∫⁻ x in E, ∑ k ∈ Finset.range M, (Y k).indicator (fun x => ENNReal.ofReal (g k x)) x :=
        lintegral_mono hTY
    _ = ∑ k ∈ Finset.range M, ∫⁻ x in E, (Y k).indicator (fun x => ENNReal.ofReal (g k x)) x :=
        lintegral_finsetSum _ fun k _ => (hgm k).ennreal_ofReal.indicator (hYm k)
    _ = ∑ k ∈ Finset.range M, ENNReal.ofReal (∫ x in E, (Y k).indicator (g k) x) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hint k) (hnn k)]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ Y k <;> simp [hx]
    _ = ENNReal.ofReal (∑ k ∈ Finset.range M, ∫ x in E, (Y k).indicator (g k) x) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg_of_ae (hnn k)).symm
    _ ≤ ENNReal.ofReal ((∫ x in E, blockDivergence i ξ x) + ε) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hdiv]
        have h1 : ∑ k ∈ Finset.range M, ∫ x in E, (Y k).indicator (g k) x ≤
            ∑ k ∈ Finset.range M, ((∫ x in E, ψ k (π x) * g k x) + ε') :=
          Finset.sum_le_sum fun k _ => by linarith [happ k]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        linarith
    _ ≤ ENNReal.ofReal (∫ x in E, blockDivergence i ξ x) + ENNReal.ofReal ε :=
        ENNReal.ofReal_add_le
    _ ≤ blockPerimeter L i E + ε := by
        rw [ENNReal.ofReal_coe_nnreal]
        gcongr
        exact le_blockPerimeter hξ

end CubeWulffV2
