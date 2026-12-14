module

public import CubeWulffV2.Products.Basics
public import CubeWulffV2.Asymmetry

@[expose] public section

/-! For the cube the anisotropic perimeter and the asymmetry of Appendix A are those
of Theorem 1; the constant `c_1`. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

theorem closure_cube (n : ℕ) :
    closure (cube n) = Set.pi Set.univ (fun _ : Fin n => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  rw [cube_eq_pi, closure_pi_set]
  congr 1
  funext _
  exact closure_Ioo (by norm_num)

/-- Divergence of a field whose `i`-th component is `c i * f i y`. -/
theorem divergence_coord {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Space n → ℝ) (x : Space n)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    divergence (fun y i => c i * f i y) x = ∑ i, c i * fderiv ℝ (f i) x (Pi.single i 1) := by
  have hG : DifferentiableAt ℝ (fun y (i : Fin n) => c i * f i y) x :=
    differentiableAt_pi.2 fun i => (hf i).const_mul (c i)
  rw [divergence_block]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := (hasFDerivAt_pi'.1 hG.hasFDerivAt k).fderiv
  have h2 : fderiv ℝ (fun y => c k * f k y) x = c k • fderiv ℝ (f k) x :=
    fderiv_const_mul (hf k) (c k)
  have h3 := congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single k 1)) (hk.symm.trans h2)
  simpa using h3

theorem integral_divergence_coord {n : ℕ} (E : Set (Space n)) (c : Fin n → ℝ)
    (f : Fin n → Space n → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i)) :
    ∫ x in E, divergence (fun y i => c i * f i y) x =
      ∑ i, c i * ∫ x in E, fderiv ℝ (f i) x (Pi.single i 1) := by
  have hdiff : ∀ i x, DifferentiableAt ℝ (f i) x := fun i x =>
    ((hf i).differentiable one_ne_zero) x
  simp_rw [divergence_coord c f _ (fun i => hdiff i _)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_const_mul _ _
  · intro i _
    refine Integrable.integrableOn ?_
    refine Integrable.const_mul ?_ _
    have hcont : Continuous fun x => fderiv ℝ (f i) x (Pi.single i 1) :=
      ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hcont.integrable_of_hasCompactSupport ?_
    exact ((hc i).fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L (Pi.single i 1))
      (by simp)

/-- A finite sum of suprema is bounded as soon as all sums of choices are. -/
theorem sum_iSup_le_of_forall {ι β : Type*} [DecidableEq ι] [Nonempty β] (g : ι → β → ℝ≥0∞)
    (c : ℝ≥0∞) (s : Finset ι) :
    ∀ k : ℝ≥0∞, (∀ Φ : ι → β, k + ∑ i ∈ s, g i (Φ i) ≤ c) → k + ∑ i ∈ s, ⨆ b, g i b ≤ c := by
  induction s using Finset.induction_on with
  | empty => intro k h; simpa using h (fun _ => Classical.arbitrary β)
  | insert a s ha ih =>
    intro k h
    rw [Finset.sum_insert ha, ← add_assoc, ENNReal.add_iSup, ENNReal.iSup_add]
    refine iSup_le fun b => ih (k + g a b) fun Φ => ?_
    have := h (Function.update Φ a b)
    rw [Finset.sum_insert ha, Function.update_self] at this
    rw [add_assoc]
    convert this using 3
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (by rintro rfl; exact ha hi)]

instance (n : ℕ) : Nonempty (PerimeterTest n) :=
  ⟨⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, fun _ => by simp⟩⟩

/-- `P_K = P_n` for `K = Q_n`. -/
theorem anisoPerimeter_cube (n : ℕ) (E : Set (Space n)) :
    anisoPerimeter (cube n) E = perimeterENN E := by
  unfold perimeterENN
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  apply le_antisymm
  · refine iSup₂_le fun X hX => ?_
    have hXi : ∀ i, ContDiff ℝ 1 fun y => X y i := contDiff_pi.1 hX.contDiff
    let φ : Fin n → PerimeterTest n := fun i =>
      ⟨fun y => 2 * X y i, contDiff_const.mul (hXi i),
        hX.hasCompactSupport.comp_left (g := fun v : Space n => 2 * v i) (by simp),
        fun y => by
          have hm := hX.mem_closure y
          rw [closure_cube] at hm
          have := (Set.mem_univ_pi.1 hm) i
          rw [abs_mul, abs_two]
          have := abs_le.2 this
          linarith⟩
    have hEq : X = fun y i => (1 / 2 : ℝ) * (φ i).1 y := by
      funext y i; simp [φ]
    have hint := integral_divergence_coord E (fun _ => (1 / 2 : ℝ)) (fun i => (φ i).1)
      (fun i => (φ i).2.1) (fun i => (φ i).2.2.1)
    rw [← hEq] at hint
    rw [hint, ENNReal.div_eq_inv_mul, h2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    calc ENNReal.ofReal (∑ i, 1 / 2 * ∫ x in E, fderiv ℝ (φ i).1 x (Pi.single i 1))
        ≤ ENNReal.ofReal (2⁻¹ * ∑ i, |∫ x in E, fderiv ℝ (φ i).1 x (Pi.single i 1)|) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => by
            have := le_abs_self (∫ x in E, fderiv ℝ (φ i).1 x (Pi.single i 1))
            linarith
      _ = ENNReal.ofReal 2⁻¹ *
            ∑ i, ENNReal.ofReal |∫ x in E, fderiv ℝ (φ i).1 x (Pi.single i 1)| := by
          rw [ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
      _ ≤ ENNReal.ofReal 2⁻¹ * ∑ i, directionalVariation E i := by
          gcongr with i
          exact le_iSup (fun ψ : PerimeterTest n =>
            ENNReal.ofReal |∫ x in E, fderiv ℝ ψ.1 x (Pi.single i 1)|) (φ i)
  · rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    have key := sum_iSup_le_of_forall
      (fun i (ψ : PerimeterTest n) => ENNReal.ofReal |∫ x in E, fderiv ℝ ψ.1 x (Pi.single i 1)|)
      (anisoPerimeter (cube n) E * 2) Finset.univ 0
    simp only [zero_add] at key
    refine key fun Φ => ?_
    set b : Fin n → ℝ := fun i => ∫ x in E, fderiv ℝ (Φ i).1 x (Pi.single i 1) with hb
    let s : Fin n → ℝ := fun i => if 0 ≤ b i then 1 else -1
    have hs : ∀ i, s i * b i = |b i| := by
      intro i
      by_cases h : 0 ≤ b i
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (not_le.1 h)]
    have hs1 : ∀ i, |s i| = 1 := fun i => by by_cases h : 0 ≤ b i <;> simp [s, h]
    let X : Space n → Space n := fun y i => (s i / 2) * (Φ i).1 y
    have hXtest : IsTestField (cube n) X := by
      refine ⟨contDiff_pi.2 fun i => contDiff_const.mul (Φ i).2.1, ?_, ?_⟩
      · have hsub : tsupport X ⊆ ⋃ i, tsupport (Φ i).1 := by
          refine closure_minimal ?_ (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
          intro y hy
          by_contra hcon
          simp only [Set.mem_iUnion, not_exists] at hcon
          apply hy
          funext i
          have := image_eq_zero_of_notMem_tsupport (hcon i)
          simp [X, this]
        exact IsCompact.of_isClosed_subset (isCompact_iUnion fun i => (Φ i).2.2.1)
          (isClosed_tsupport _) hsub
      · intro y
        rw [closure_cube]
        refine Set.mem_univ_pi.2 fun i => ?_
        have h1 := (Φ i).2.2.2 y
        have h2 : |X y i| ≤ 1 / 2 := by
          simp only [X, abs_mul, abs_div, hs1, abs_two]
          linarith
        exact abs_le.1 h2
    have hint := integral_divergence_coord E (fun i => s i / 2) (fun i => (Φ i).1)
      (fun i => (Φ i).2.1) (fun i => (Φ i).2.2.1)
    have hle := le_anisoPerimeter (E := E) hXtest
    rw [hint] at hle
    have hval : ∑ i, s i / 2 * ∫ x in E, fderiv ℝ (Φ i).1 x (Pi.single i 1) =
        (∑ i, |b i|) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hs i]; ring
    rw [hval, ENNReal.ofReal_div_of_pos (by norm_num), ← h2,
      ENNReal.div_le_iff (by norm_num) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)] at hle
    exact hle

/-- `A_K = α_n` for `K = Q_n`. -/
theorem anisoAsymmetry_cube (n : ℕ) (E : Set (Space n)) :
    anisoAsymmetry (cube n) E = alpha n E := by
  unfold anisoAsymmetry alpha iInf
  congr 1
  ext y
  have h : ∀ z : Space n, z +ᵥ cube n = translatedCube n z := by
    intro z
    ext x
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, translatedCube, sub_eq_add_neg, add_comm]
  simp [h]

theorem isWulffShape_cube {n : ℕ} : IsWulffShape (cube n) := by
  rw [cube_eq_pi]
  exact ⟨isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo,
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _,
    convex_pi fun _ _ => convex_Ioo _ _,
    mem_univ_pi.2 fun _ => by norm_num⟩

/-- The constant `c_1` of (58) is smaller than the constant `1/4` of Theorem 1. -/
theorem productConstant_one_lt : productConstant 1 < 1 / 4 := by
  unfold productConstant
  rw [Nat.cast_one, Real.sqrt_one, one_mul, div_one]
  have ht0 : 0 ≤ tiltConstant := tiltConstant_pos.le
  have ht1 : tiltConstant < 1 := tiltConstant_lt_one
  have hf : 1 ≤ fitConstant 1 := one_le_fitConstant 1
  have htsq : tiltConstant ^ 2 < 1 := by nlinarith
  have hden : 4 ≤ 4 * (1 + fitConstant 1) ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- `c_1 > 1/108`. -/
theorem productConstant_one_gt : (1 : ℝ) / 108 < productConstant 1 := by
  unfold productConstant
  rw [Nat.cast_one, Real.sqrt_one, one_mul, div_one]
  have ht : (0.6321 : ℝ) < tiltConstant := by
    unfold tiltConstant
    linarith [Real.exp_neg_one_lt_d9]
  have hf : fitConstant 1 < 2.2755 := by
    unfold fitConstant
    rw [fmpConstant_one]
    apply max_lt
    · rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    · have hlog := Real.log_two_gt_d9
      have hsub : (1 / 2.2755 : ℝ) ^ 2 < Real.log 2 - 1 / 2 := by linarith
      have hsqrt : (1 / 2.2755 : ℝ) < Real.sqrt (Real.log 2 - 1 / 2) := by
        rw [Real.lt_sqrt (by norm_num)]
        exact hsub
      have hpos : 0 < Real.sqrt (Real.log 2 - 1 / 2) := by linarith
      rw [div_lt_iff₀ hpos]
      linarith
  have hf0 : 0 ≤ fitConstant 1 := by linarith [one_le_fitConstant 1]
  have hden_pos : 0 < 4 * (1 + fitConstant 1) ^ 2 := by positivity
  rw [lt_div_iff₀ hden_pos]
  nlinarith

end CubeWulffV2
