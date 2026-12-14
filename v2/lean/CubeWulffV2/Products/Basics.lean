module

public import CubeWulffV2.Products.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Appendix A: elementary properties of the divergence, the anisotropic perimeter,
the asymmetry, sections and the constants. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

set_option linter.unusedSectionVars false

theorem divergence_zero (x : V) : divergence (fun _ : V => (0 : V)) x = 0 := by
  simp [divergence]

theorem isTestField_zero {K : Set V} (h : (0 : V) ∈ closure K) :
    IsTestField K (fun _ : V => (0 : V)) := by
  exact ⟨contDiff_const, HasCompactSupport.zero, fun _ => h⟩

theorem continuous_divergence {X : V → V} (hX : ContDiff ℝ 1 X) : Continuous (divergence X) := by
  have hc : Continuous (fun L : V →L[ℝ] V => LinearMap.trace ℝ V L.toLinearMap) :=
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ))
  exact hc.comp (hX.continuous_fderiv one_ne_zero)

theorem hasCompactSupport_divergence {X : V → V} (hX : HasCompactSupport X) :
    HasCompactSupport (divergence X) := by
  exact (hX.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : V →L[ℝ] V => LinearMap.trace ℝ V L.toLinearMap) (by simp)

theorem integrable_divergence {X : V → V} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    Integrable (divergence X) volume := by
  exact (continuous_divergence hX).integrable_of_hasCompactSupport
    (hasCompactSupport_divergence hc)

theorem le_anisoPerimeter {K E : Set V} {X : V → V} (hX : IsTestField K X) :
    ENNReal.ofReal (∫ x in E, divergence X x) ≤ anisoPerimeter K E := by
  exact le_iSup₂ (f := fun X (_ : IsTestField K X) => ENNReal.ofReal (∫ x in E, divergence X x))
    X hX

theorem anisoPerimeter_congr_ae {K E F : Set V} (h : E =ᵐ[volume] F) :
    anisoPerimeter K E = anisoPerimeter K F := by
  unfold anisoPerimeter
  rw [Measure.restrict_congr_set h]

theorem anisoPerimeter_of_volume_eq_zero {K E : Set V} (h : volume E = 0) :
    anisoPerimeter K E = 0 := by
  unfold anisoPerimeter
  rw [Measure.restrict_eq_zero.2 h]
  simp

theorem anisoAsymmetry_nonneg (K E : Set V) : 0 ≤ anisoAsymmetry K E := by
  exact le_ciInf fun _ => ENNReal.toReal_nonneg

theorem anisoAsymmetry_le (K E : Set V) (z : V) :
    anisoAsymmetry K E ≤ (volume (E ∆ (z +ᵥ K))).toReal := by
  exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg⟩ z

theorem anisoAsymmetry_le_two {K E : Set V} (hK : volume K = 1) (hE : volume E = 1) :
    anisoAsymmetry K E ≤ 2 := by
  have h : volume (E ∆ ((0 : V) +ᵥ K)) ≤ 2 := by
    rw [zero_vadd]
    refine (measure_mono symmDiff_le_sup).trans ((measure_union_le _ _).trans ?_)
    rw [hE, hK]; norm_num
  refine (anisoAsymmetry_le K E 0).trans ?_
  refine (ENNReal.toReal_mono (by norm_num) h).trans ?_
  norm_num

theorem abs_anisoAsymmetry_sub_le {K E F : Set V} (hK : volume K ≠ ∞) (hE : volume E ≠ ∞)
    (hF : volume F ≠ ∞) :
    |anisoAsymmetry K E - anisoAsymmetry K F| ≤ (volume (E ∆ F)).toReal := by
  have key : ∀ A B : Set V, volume A ≠ ∞ → volume B ≠ ∞ →
      anisoAsymmetry K A ≤ anisoAsymmetry K B + (volume (A ∆ B)).toReal := by
    intro A B hA hB
    have : anisoAsymmetry K A - (volume (A ∆ B)).toReal ≤ anisoAsymmetry K B := by
      refine le_ciInf fun z => ?_
      have hz : volume (z +ᵥ K) ≠ ∞ := by rwa [measure_vadd]
      have h1 : volume (A ∆ (z +ᵥ K)) ≤ volume (A ∆ B) + volume (B ∆ (z +ᵥ K)) :=
        measure_symmDiff_le _ _ _
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨measure_symmDiff_ne_top hA hB, measure_symmDiff_ne_top hB hz⟩) h1
      rw [ENNReal.toReal_add (measure_symmDiff_ne_top hA hB) (measure_symmDiff_ne_top hB hz)]
        at h2
      linarith [anisoAsymmetry_le K A z]
    linarith
  rw [abs_sub_le_iff]
  constructor
  · linarith [key E F hE hF]
  · have := key F E hF hE
    rw [symmDiff_comm] at this
    linarith

theorem anisoAsymmetry_congr_ae {K E F : Set V} (h : E =ᵐ[volume] F) :
    anisoAsymmetry K E = anisoAsymmetry K F := by
  unfold anisoAsymmetry
  congr 1
  ext z
  rw [measure_congr (h.symmDiff (Filter.EventuallyEqSet.refl _ (z +ᵥ K)))]

theorem IsWulffShape.zero_mem_closure {K : Set V} (hK : IsWulffShape K) : (0 : V) ∈ closure K := by
  exact subset_closure hK.zero_mem

theorem IsWulffShape.measurableSet {K : Set V} (hK : IsWulffShape K) : MeasurableSet K := by
  exact hK.isOpen.measurableSet

theorem IsWulffShape.volume_ne_top {K : Set V} (hK : IsWulffShape K) : volume K ≠ ∞ := by
  exact hK.isBounded.measure_lt_top.ne

theorem IsWulffShape.volume_pos {K : Set V} (hK : IsWulffShape K) : 0 < volume K := by
  exact hK.isOpen.measure_pos volume ⟨0, hK.zero_mem⟩

theorem IsWulffShape.convex_closure {K : Set V} (hK : IsWulffShape K) : Convex ℝ (closure K) := by
  exact hK.convex.closure

end General

variable {d m : ℕ}

/-- The divergence in coordinates on a block. -/
theorem divergence_block (η : Block d → Block d) (ζ : Block d) :
    divergence η ζ = ∑ k, fderiv ℝ η ζ (Pi.single k 1) k := by
  rw [divergence, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin d)), Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  rfl

/-- The derivative of `ζ ↦ Function.update x i ζ`, applied to a vector. -/
theorem pi_single_id_apply (i : Fin m) (v : Block d) :
    (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (Block d))) :
      Block d →L[ℝ] ProdSpace d m) v = Pi.single i v := by
  ext j l
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- The block divergence in coordinates. -/
theorem blockDivergence_eq {ξ : ProdSpace d m → Block d} {x : ProdSpace d m}
    (hξ : DifferentiableAt ℝ ξ x) (i : Fin m) :
    blockDivergence i ξ x = ∑ k, fderiv ℝ ξ x (Pi.single i (Pi.single k 1)) k := by
  rw [blockDivergence, divergence_block]
  have h1 : HasFDerivAt (fun ζ : Block d => ξ (Function.update x i ζ))
      ((fderiv ℝ ξ x).comp (.pi (Pi.single i (.id ℝ (Block d))))) (x i) := by
    have hu := hasFDerivAt_update (𝕜 := ℝ) x (i := i) (x i)
    have hξ' : HasFDerivAt ξ (fderiv ℝ ξ x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact hξ.hasFDerivAt
    exact hξ'.comp (x i) hu
  rw [h1.fderiv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.comp_apply, pi_single_id_apply]

/-- The divergence on `(ℝ^d)^m` is the sum of the block divergences of the blocks. -/
theorem divergence_prodSpace {X : ProdSpace d m → ProdSpace d m} {x : ProdSpace d m}
    (hX : DifferentiableAt ℝ X x) :
    divergence X x = ∑ i, blockDivergence i (fun y => X y i) x := by
  rw [divergence, LinearMap.trace_eq_matrix_trace ℝ
    (Pi.basis (fun _ : Fin m => Pi.basisFun ℝ (Fin d))), Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hasFDerivAt_pi'.1 hX.hasFDerivAt i
  rw [blockDivergence_eq hi.differentiableAt, hi.fderiv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, Pi.basisFun_apply,
    Pi.basisFun_repr]
  rfl

theorem blockSection_update (E : Set (ProdSpace d m)) (i : Fin m) (x : ProdSpace d m)
    (ζ : Block d) : blockSection E i (Function.update x i ζ) = blockSection E i x := by
  ext ζ'
  simp [blockSection]

theorem measurableSet_blockSection {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (i : Fin m)
    (x : ProdSpace d m) : MeasurableSet (blockSection E i x) := by
  exact hE.preimage (measurable_update x (a := i))

theorem isBounded_blockSection {E : Set (ProdSpace d m)} (hE : Bornology.IsBounded E) (i : Fin m)
    (x : ProdSpace d m) : Bornology.IsBounded (blockSection E i x) := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : Block d)) (r := R)).subset fun ζ hζ => ?_
  have := hR hζ
  simp only [Metric.mem_closedBall, dist_zero_right] at this ⊢
  calc ‖ζ‖ = ‖Function.update x i ζ i‖ := by simp
    _ ≤ ‖Function.update x i ζ‖ := norm_le_pi_norm _ i
    _ ≤ R := this

theorem volume_blockSection_ne_top {E : Set (ProdSpace d m)} (hE : Bornology.IsBounded E)
    (i : Fin m) (x : ProdSpace d m) : volume (blockSection E i x) ≠ ∞ := by
  exact (isBounded_blockSection hE i x).measure_lt_top.ne

theorem lmarginal_singleton_indicator {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (i : Fin m)
    (x : ProdSpace d m) :
    lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}
      (E.indicator fun _ => (1 : ℝ≥0∞)) x = volume (blockSection E i x) := by
  rw [lmarginal_singleton, ← lintegral_indicator_one (measurableSet_blockSection hE i x)]
  rfl

theorem measurable_volume_blockSection {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) : Measurable (fun x => volume (blockSection E i x)) := by
  have : (fun x => volume (blockSection E i x)) =
      lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}
        (E.indicator fun _ => (1 : ℝ≥0∞)) :=
    funext fun x => (lmarginal_singleton_indicator hE i x).symm
  rw [this]
  exact (measurable_const.indicator hE).lmarginal _

/-- Fubini: the volume is the integral of the measures of the sections. -/
theorem volume_eq_lmarginal_blockSection {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (i : Fin m) (x₀ : ProdSpace d m) :
    volume E = lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
      (fun x => volume (blockSection E i x)) x₀ := by
  have hf : Measurable (E.indicator (1 : ProdSpace d m → ℝ≥0∞)) :=
    measurable_const.indicator hE
  rw [← lintegral_indicator_one hE, volume_pi, lintegral_eq_lmarginal_univ x₀]
  have : (Finset.univ : Finset (Fin m)) = {i}ᶜ ∪ {i} := by simp
  rw [this, lmarginal_union _ _ hf disjoint_compl_left]
  congr 1
  funext x
  exact lmarginal_singleton_indicator hE i x

theorem isWulffShape_pi {K : Fin m → Set (Block d)} (hK : ∀ i, IsWulffShape (K i)) :
    IsWulffShape (Set.pi univ K) := by
  exact ⟨isOpen_set_pi finite_univ fun i _ => (hK i).isOpen,
    Bornology.IsBounded.pi fun i => (hK i).isBounded, convex_pi fun i _ => (hK i).convex,
    mem_univ_pi.2 fun i => (hK i).zero_mem⟩

theorem volume_pi_univ_eq_one {K : Fin m → Set (Block d)} (hK : ∀ i, volume (K i) = 1) :
    volume (Set.pi univ K) = 1 := by
  rw [volume_pi_pi]
  simp [hK]

theorem vadd_pi_univ (z : ProdSpace d m) (K : Fin m → Set (Block d)) :
    z +ᵥ Set.pi univ K = Set.pi univ (fun i => z i +ᵥ K i) := by
  ext y
  simp [Set.mem_vadd_set_iff_neg_vadd_mem]

theorem tiltConstant_pos : 0 < tiltConstant := by
  unfold tiltConstant
  have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)
  linarith

theorem tiltConstant_lt_one : tiltConstant < 1 := by
  unfold tiltConstant
  linarith [Real.exp_pos (-1)]

theorem fmpConstant_one : fmpConstant 1 = 2 := by
  simp [fmpConstant]

theorem fmpConstant_pos {d : ℕ} (hd : 1 ≤ d) : 0 < fmpConstant d := by
  unfold fmpConstant
  split_ifs with h1
  · norm_num
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hdpos : (0 : ℝ) < d := by linarith
    have hexp : ((d : ℝ) - 1) / d < 1 := by rw [div_lt_one hdpos]; linarith
    have h2 : (2 : ℝ) ^ (((d : ℝ) - 1) / d) < 2 := by
      calc (2 : ℝ) ^ (((d : ℝ) - 1) / d) < 2 ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
        _ = 2 := Real.rpow_one 2
    apply div_pos
    · positivity
    · exact Real.rpow_pos_of_pos (by linarith) _

theorem one_le_fitConstant (d : ℕ) : 1 ≤ fitConstant d := by
  unfold fitConstant
  refine le_trans ?_ (le_max_right _ _)
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hpos : 0 < Real.log 2 - 1 / 2 := by linarith
  have hs : Real.sqrt (Real.log 2 - 1 / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hs0 : 0 < Real.sqrt (Real.log 2 - 1 / 2) := Real.sqrt_pos.2 hpos
  rw [le_div_iff₀ hs0]
  linarith

theorem productConstant_pos {d : ℕ} (hd : 1 ≤ d) : 0 < productConstant d := by
  unfold productConstant
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht := tiltConstant_pos
  have hf : 0 ≤ fitConstant d / Real.sqrt d :=
    div_nonneg (by linarith [one_le_fitConstant d]) (Real.sqrt_nonneg _)
  have h1 : 0 < 1 + fitConstant d / Real.sqrt d := by linarith
  exact div_pos (by positivity) (mul_pos four_pos (pow_pos h1 2))

end CubeWulffV2
