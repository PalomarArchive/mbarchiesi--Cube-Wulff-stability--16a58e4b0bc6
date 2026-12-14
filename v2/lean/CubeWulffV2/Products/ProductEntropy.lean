module

public import CubeWulffV2.Products.Fubini

@[expose] public section

/-! Lemma 6, inequalities (48) `0 ≤ I_i ≤ J`, for bounded sets, with the integrals
written over `E`: `∫_E log v_i(x) dx = ∫ v_i log v_i dy` and
`∫_E log p_i(x_i) dx = ∫ p_i log p_i dz`. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

namespace ProductEntropy

/-- The marginal `p_B` of `E` on the blocks of `B`, as a function on the whole space
(it depends only on the blocks `x k`, `k ∈ B`). -/
noncomputable def marg (E : Set (ProdSpace d m)) (B : Finset (Fin m)) (x : ProdSpace d m) :
    ℝ≥0∞ :=
  lmarginal (fun _ : Fin m => (volume : Measure (Block d))) Bᶜ
    (E.indicator fun _ => (1 : ℝ≥0∞)) x

/-- The integral `g(B) = ∫_E log p_B`. -/
noncomputable def logInt (E : Set (ProdSpace d m)) (B : Finset (Fin m)) : ℝ :=
  ∫ x in E, Real.log (marg E B x).toReal

theorem measurable_marg {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (B : Finset (Fin m)) :
    Measurable (marg E B) :=
  (measurable_const.indicator hE).lmarginal _

theorem marg_congr (E : Set (ProdSpace d m)) (B : Finset (Fin m)) {x y : ProdSpace d m}
    (h : ∀ k ∈ B, x k = y k) : marg E B x = marg E B y := by
  unfold marg
  exact lmarginal_congr _ _ fun k hk => h k (by simpa using hk)

theorem marg_univ (E : Set (ProdSpace d m)) (x : ProdSpace d m) :
    marg E Finset.univ x = E.indicator (fun _ => (1 : ℝ≥0∞)) x := by
  simp [marg]

theorem marg_empty {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (x : ProdSpace d m) :
    marg E ∅ x = volume E := by
  unfold marg
  rw [Finset.compl_empty, ← lintegral_eq_lmarginal_univ x, ← volume_pi]
  exact lintegral_indicator_one hE

/-- Integrating `p_B` over the blocks of `s ⊆ B` gives `p_{B \ s}`. -/
theorem lmarginal_marg {E : Set (ProdSpace d m)} (hE : MeasurableSet E) {s B : Finset (Fin m)}
    (hs : s ⊆ B) (x : ProdSpace d m) :
    lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s (marg E B) x =
      marg E (B \ s) x := by
  unfold marg
  rw [← lmarginal_union _ _ (measurable_const.indicator hE)
    ((disjoint_compl_right (a := B)).mono_left hs)]
  have : s ∪ Bᶜ = (B \ s)ᶜ := by
    ext k
    have := @hs k
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    tauto
  rw [this]

/-- Fubini in the `j`-th block: `p_B(x) = ∫ p_{B ∪ {j}}(x with x_j = t) dt`. -/
theorem lintegral_marg_insert {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    {B : Finset (Fin m)} {j : Fin m} (hj : j ∉ B) (x : ProdSpace d m) :
    ∫⁻ t, marg E (insert j B) (Function.update x j t) = marg E B x := by
  have h := lmarginal_marg hE (s := {j}) (B := insert j B) (by simp) x
  rw [lmarginal_singleton] at h
  refine h.trans ?_
  rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self j),
    Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hj]

/-- A bounded function supported (in the blocks of `s`) in a ball has finite marginal. -/
theorem lmarginal_le_mul_ball (s : Finset (Fin m)) {h : ProdSpace d m → ℝ≥0∞} {C : ℝ≥0∞}
    {R : ℝ} (hR0 : 0 ≤ R) (hC : ∀ x, h x ≤ C) (hR : ∀ x, h x ≠ 0 → ∀ k ∈ s, ‖x k‖ ≤ R)
    (x₀ : ProdSpace d m) :
    lmarginal (fun _ : Fin m => (volume : Measure (Block d))) s h x₀ ≤
      C * (Measure.pi fun _ : s => (volume : Measure (Block d)))
        (Metric.closedBall (0 : (j : s) → Block d) R) := by
  unfold lmarginal
  have hS : MeasurableSet (Metric.closedBall (0 : (j : s) → Block d) R) :=
    Metric.isClosed_closedBall.measurableSet
  calc ∫⁻ z : (j : s) → Block d, h (Function.updateFinset x₀ s z) ∂(Measure.pi fun _ => volume)
      ≤ ∫⁻ z : (j : s) → Block d, C * (Metric.closedBall (0 : (j : s) → Block d) R).indicator
          (fun _ => (1 : ℝ≥0∞)) z ∂(Measure.pi fun _ => volume) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ Metric.closedBall (0 : (j : s) → Block d) R
        · simpa [hz] using hC _
        · have : h (Function.updateFinset x₀ s z) = 0 := by
            by_contra hne
            apply hz
            simp only [Metric.mem_closedBall, dist_zero_right]
            refine (pi_norm_le_iff_of_nonneg hR0).2 fun k => ?_
            have := hR _ hne k k.2
            simpa [Function.updateFinset_def, k.2] using this
          simp [this]
    _ = C * (Measure.pi fun _ : s => (volume : Measure (Block d)))
          (Metric.closedBall (0 : (j : s) → Block d) R) := by
        rw [lintegral_const_mul _ (measurable_const.indicator hS)]
        congr 1
        exact lintegral_indicator_one hS

theorem exists_radius {E : Set (ProdSpace d m)} (hb : Bornology.IsBounded E) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ E, ∀ k, ‖x k‖ ≤ R := by
  obtain ⟨R, hR0, hR⟩ := hb.subset_closedBall_lt 0 0
  refine ⟨R, hR0.le, fun x hx k => ?_⟩
  have := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact (norm_le_pi_norm x k).trans this

section Bounded

variable {E : Set (ProdSpace d m)} {R : ℝ}

theorem marg_le (hR0 : 0 ≤ R) (hR : ∀ x ∈ E, ∀ k, ‖x k‖ ≤ R) (B : Finset (Fin m))
    (x : ProdSpace d m) :
    marg E B x ≤ (Measure.pi fun _ : (Bᶜ : Finset (Fin m)) => (volume : Measure (Block d)))
        (Metric.closedBall (0 : (j : (Bᶜ : Finset (Fin m))) → Block d) R) := by
  have h := lmarginal_le_mul_ball Bᶜ (h := E.indicator fun _ => (1 : ℝ≥0∞)) (C := 1) hR0
    (fun y => by by_cases hy : y ∈ E <;> simp [hy])
    (fun y hy k _ => hR y (Set.mem_of_indicator_ne_zero hy) k) x
  rwa [one_mul] at h

theorem marg_ne_top (hR0 : 0 ≤ R) (hR : ∀ x ∈ E, ∀ k, ‖x k‖ ≤ R) (B : Finset (Fin m))
    (x : ProdSpace d m) : marg E B x ≠ ∞ :=
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne (marg_le hR0 hR B x)

theorem norm_le_of_marg_ne_zero (hR : ∀ x ∈ E, ∀ k, ‖x k‖ ≤ R) {B : Finset (Fin m)}
    {x : ProdSpace d m} (hx : marg E B x ≠ 0) : ∀ k ∈ B, ‖x k‖ ≤ R := by
  intro k hk
  by_contra hlt
  apply hx
  unfold marg lmarginal
  have : ∀ z : (j : (Bᶜ : Finset (Fin m))) → Block d,
      E.indicator (fun _ => (1 : ℝ≥0∞)) (Function.updateFinset x Bᶜ z) = 0 := by
    intro z
    refine Set.indicator_of_notMem (fun hz => hlt ?_) _
    have := hR _ hz k
    have hk' : k ∉ (Bᶜ : Finset (Fin m)) := by simpa using hk
    simpa [Function.updateFinset_def, hk'] using this
  simp [this]

/-- Fubini on `E` for a function of the blocks of `B`: `∫_E g = ∫ g p_B` over those blocks. -/
theorem setLIntegral_eq_lmarginal_mul_marg (hE : MeasurableSet E) (B : Finset (Fin m))
    {g : ProdSpace d m → ℝ≥0∞} (hg : Measurable g)
    (hgB : ∀ x y, (∀ k ∈ B, x k = y k) → g x = g y) (x₀ : ProdSpace d m) :
    ∫⁻ x in E, g x = lmarginal (fun _ : Fin m => (volume : Measure (Block d))) B
      (fun x => g x * marg E B x) x₀ := by
  have hf : Measurable (E.indicator g) := hg.indicator hE
  rw [← lintegral_indicator hE, volume_pi, lintegral_eq_lmarginal_univ x₀]
  have : (Finset.univ : Finset (Fin m)) = B ∪ Bᶜ := by simp
  rw [this, lmarginal_union _ _ hf disjoint_compl_right]
  congr 1
  funext x
  unfold marg lmarginal
  have h1 : ∀ z : (j : (Bᶜ : Finset (Fin m))) → Block d,
      E.indicator g (Function.updateFinset x Bᶜ z) =
        g x * E.indicator (fun _ => (1 : ℝ≥0∞)) (Function.updateFinset x Bᶜ z) := by
    intro z
    have hgz : g (Function.updateFinset x Bᶜ z) = g x := by
      refine hgB _ _ fun k hk => ?_
      have hk' : k ∉ (Bᶜ : Finset (Fin m)) := by simpa using hk
      simp [Function.updateFinset_def, hk']
    by_cases hz : Function.updateFinset x Bᶜ z ∈ E
    · simp [hz, hgz]
    · simp [hz]
  simp_rw [h1]
  exact lintegral_const_mul _ ((measurable_const.indicator hE).comp measurable_updateFinset)

theorem abs_log_mul_le {s M : ℝ} (hs : 0 ≤ s) (hsM : s ≤ M) : |Real.log s| * s ≤ M ^ 2 + 1 := by
  rcases hs.eq_or_lt with rfl | hpos
  · simp
    positivity
  · have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at h2
    have hi := inv_pos.2 hpos
    have h3 : |Real.log s| ≤ s + s⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
    calc |Real.log s| * s ≤ (s + s⁻¹) * s := mul_le_mul_of_nonneg_right h3 hs
      _ = s ^ 2 + 1 := by field_simp
      _ ≤ M ^ 2 + 1 := by nlinarith

theorem integrableOn_log_marg (hE : MeasurableSet E) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ E, ∀ k, ‖x k‖ ≤ R) (B : Finset (Fin m)) :
    IntegrableOn (fun x => Real.log (marg E B x).toReal) E := by
  have hm := measurable_marg hE B
  refine ⟨(hm.ennreal_toReal.log).aestronglyMeasurable, ?_⟩
  set M := (Measure.pi fun _ : (Bᶜ : Finset (Fin m)) => (volume : Measure (Block d)))
        (Metric.closedBall (0 : (j : (Bᶜ : Finset (Fin m))) → Block d) R) with hMdef
  have hM : M ≠ ∞ := measure_closedBall_lt_top.ne
  have key : ∀ x, ‖Real.log (marg E B x).toReal‖ₑ * marg E B x ≤
      ENNReal.ofReal (M.toReal ^ 2 + 1) := by
    intro x
    have hx := marg_ne_top hR0 hR B x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hx, ENNReal.toReal_ofReal
      ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_log_mul_le ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hM (marg_le hR0 hR B x)))
  show ∫⁻ x in E, ‖Real.log (marg E B x).toReal‖ₑ < ∞
  rw [setLIntegral_eq_lmarginal_mul_marg hE B (g := fun x => ‖Real.log (marg E B x).toReal‖ₑ)
    hm.ennreal_toReal.log.enorm (fun x y h => by rw [marg_congr E B h]) 0]
  refine lt_of_le_of_lt (lmarginal_le_mul_ball B hR0 key (fun x hx => ?_) 0) ?_
  · exact norm_le_of_marg_ne_zero hR (right_ne_zero_of_mul hx)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

theorem ae_marg_pos (hE : MeasurableSet E) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ E, ∀ k, ‖x k‖ ≤ R) (B : Finset (Fin m)) :
    ∀ᵐ x ∂volume.restrict E, 0 < (marg E B x).toReal := by
  set Z : Set (ProdSpace d m) := {x | marg E B x = 0} with hZdef
  have hZ : MeasurableSet Z := measurable_marg hE B (measurableSet_singleton 0)
  have hZB : ∀ x y, (∀ k ∈ B, x k = y k) →
      Z.indicator (fun _ => (1 : ℝ≥0∞)) x = Z.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro x y h
    have hxy : x ∈ Z ↔ y ∈ Z := by
      simp only [Z, Set.mem_ofPred_eq, marg_congr E B h]
    by_cases hx : x ∈ Z
    · simp [hx, hxy.1 hx]
    · simp [hx, mt hxy.2 hx]
  have h0 : volume.restrict E Z = 0 := by
    rw [← lintegral_indicator_one hZ]
    rw [show (1 : ProdSpace d m → ℝ≥0∞) = fun _ => 1 from rfl,
      setLIntegral_eq_lmarginal_mul_marg hE B (measurable_const.indicator hZ) hZB 0]
    have : (fun x => Z.indicator (fun _ => (1 : ℝ≥0∞)) x * marg E B x) = fun _ => 0 := by
      funext x
      by_cases hx : x ∈ Z
      · simp only [Z, Set.mem_ofPred_eq] at hx
        simp [hx]
      · simp [hx]
    rw [this]
    simp [lmarginal]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  exact ENNReal.toReal_pos hx (marg_ne_top hR0 hR B x)

/-- `∫_E p_{B ∪ {j}} v_j / p_B ≤ |E|`, by Fubini in the `j`-th block. -/
theorem setLIntegral_ratio_le (hE : MeasurableSet E) {B : Finset (Fin m)} {j : Fin m}
    (hj : j ∉ B) :
    ∫⁻ x in E, marg E (insert j B) x * marg E {j}ᶜ x / marg E B x ≤ volume E := by
  have ha := measurable_marg hE B
  have hb := measurable_marg hE (insert j B)
  have hv := measurable_marg hE {j}ᶜ
  have hH : Measurable (E.indicator fun x => marg E (insert j B) x * marg E {j}ᶜ x /
      marg E B x) := ((hb.mul hv).div ha).indicator hE
  rw [← lintegral_indicator hE, lintegral_eq_lmarginal_lintegral_update j hH 0]
  calc lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {j}ᶜ
        (fun x => ∫⁻ t, E.indicator (fun x => marg E (insert j B) x * marg E {j}ᶜ x /
          marg E B x) (Function.update x j t)) 0
      ≤ lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {j}ᶜ (marg E {j}ᶜ) 0 := by
        refine lmarginal_mono (fun x => ?_) 0
        have ha_upd : ∀ t, marg E B (Function.update x j t) = marg E B x := fun t =>
          marg_congr E B fun k hk => Function.update_of_ne (by rintro rfl; exact hj hk) t x
        have hv_upd : ∀ t, marg E {j}ᶜ (Function.update x j t) = marg E {j}ᶜ x := fun t =>
          marg_congr E {j}ᶜ fun k hk => Function.update_of_ne (by simpa using hk) t x
        have hpt : ∀ t, E.indicator (fun x => marg E (insert j B) x * marg E {j}ᶜ x /
            marg E B x) (Function.update x j t) ≤
            marg E (insert j B) (Function.update x j t) * (marg E {j}ᶜ x / marg E B x) := by
          intro t
          by_cases hy : Function.update x j t ∈ E
          · rw [Set.indicator_of_mem hy, ha_upd t, hv_upd t, mul_div_assoc]
          · rw [Set.indicator_of_notMem hy]
            exact bot_le
        calc ∫⁻ t, E.indicator (fun x => marg E (insert j B) x * marg E {j}ᶜ x /
              marg E B x) (Function.update x j t)
            ≤ ∫⁻ t, marg E (insert j B) (Function.update x j t) *
                (marg E {j}ᶜ x / marg E B x) := lintegral_mono hpt
          _ = (∫⁻ t, marg E (insert j B) (Function.update x j t)) *
                (marg E {j}ᶜ x / marg E B x) :=
              lintegral_mul_const _ (hb.comp (measurable_update x))
          _ = marg E B x * (marg E {j}ᶜ x / marg E B x) := by
              rw [lintegral_marg_insert hE hj x]
          _ ≤ marg E {j}ᶜ x := ENNReal.mul_div_le
    _ = volume E := by
        rw [lmarginal_marg hE subset_rfl 0, Finset.sdiff_self, marg_empty hE]

/-- The key step of the chain: `∫_E log v_j ≤ g(B) - g(B ∪ {j})`. -/
theorem logInt_step (hE : MeasurableSet E) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ E, ∀ k, ‖x k‖ ≤ R) (hEfin : volume E ≠ ∞) {B : Finset (Fin m)} {j : Fin m}
    (hj : j ∉ B) :
    ∫ x in E, Real.log (marg E {j}ᶜ x).toReal ≤ logInt E B - logInt E (insert j B) := by
  set Rf : ProdSpace d m → ℝ≥0∞ := fun x =>
    marg E (insert j B) x * marg E {j}ᶜ x / marg E B x with hRfdef
  have hRm : Measurable Rf :=
    ((measurable_marg hE _).mul (measurable_marg hE _)).div (measurable_marg hE _)
  have hRle : ∫⁻ x in E, Rf x ≤ volume E := setLIntegral_ratio_le hE hj
  have hRne : ∫⁻ x in E, Rf x ≠ ∞ := ne_top_of_le_ne_top hEfin hRle
  have hRint : IntegrableOn (fun x => (Rf x).toReal) E :=
    integrable_toReal_of_lintegral_ne_top hRm.aemeasurable hRne
  have hRi : ∫ x in E, (Rf x).toReal ≤ (volume E).toReal := by
    rw [integral_toReal hRm.aemeasurable (ae_lt_top hRm hRne)]
    exact ENNReal.toReal_mono hEfin hRle
  have hpw : ∀ᵐ x ∂volume.restrict E, Real.log (marg E {j}ᶜ x).toReal ≤
      ((Rf x).toReal - 1) + Real.log (marg E B x).toReal -
        Real.log (marg E (insert j B) x).toReal := by
    filter_upwards [ae_marg_pos hE hR0 hR B, ae_marg_pos hE hR0 hR (insert j B),
      ae_marg_pos hE hR0 hR {j}ᶜ] with x ha hb hv
    have hr : (Rf x).toReal = (marg E (insert j B) x).toReal * (marg E {j}ᶜ x).toReal /
        (marg E B x).toReal := by
      simp only [Rf, ENNReal.toReal_div, ENNReal.toReal_mul]
    have hrpos : 0 < (Rf x).toReal := by rw [hr]; positivity
    have h1 := Real.log_le_sub_one_of_pos hrpos
    rw [hr, Real.log_div (by positivity) ha.ne', Real.log_mul hb.ne' hv.ne'] at h1
    rw [hr]
    linarith
  have hlogB := integrableOn_log_marg hE hR0 hR B
  have hlogB' := integrableOn_log_marg hE hR0 hR (insert j B)
  have hc : IntegrableOn (fun _ : ProdSpace d m => (1 : ℝ)) E := integrableOn_const hEfin
  have hA : IntegrableOn (fun x => (Rf x).toReal - 1) E := hRint.sub hc
  have hA2 : IntegrableOn (fun x => (Rf x).toReal - 1 + Real.log (marg E B x).toReal) E :=
    hA.add hlogB
  calc ∫ x in E, Real.log (marg E {j}ᶜ x).toReal
      ≤ ∫ x in E, (((Rf x).toReal - 1) + Real.log (marg E B x).toReal -
          Real.log (marg E (insert j B) x).toReal) :=
        integral_mono_ae (integrableOn_log_marg hE hR0 hR {j}ᶜ)
          (hA2.sub hlogB') hpw
    _ = (∫ x in E, (Rf x).toReal) - (volume E).toReal + logInt E B - logInt E (insert j B) := by
        rw [integral_sub hA2 hlogB', integral_add hA hlogB,
          integral_sub hRint hc, setIntegral_const]
        simp [logInt, measureReal_def]
    _ ≤ logInt E B - logInt E (insert j B) := by linarith

theorem logInt_telescope (hE : MeasurableSet E) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ E, ∀ k, ‖x k‖ ≤ R) (hEfin : volume E ≠ ∞) (J : Finset (Fin m)) :
    ∀ B : Finset (Fin m), Disjoint B J →
      ∑ j ∈ J, ∫ x in E, Real.log (marg E {j}ᶜ x).toReal ≤ logInt E B - logInt E (B ∪ J) := by
  induction J using Finset.induction_on with
  | empty =>
    intro B _
    simp
  | insert j J hjJ ih =>
    intro B hBJ
    rcases Finset.disjoint_insert_right.mp hBJ with ⟨hjB, hBJ'⟩
    have hBJ'' : Disjoint (insert j B) J :=
      Finset.disjoint_insert_left.2 ⟨hjJ, hBJ'⟩
    have h1 := logInt_step hE hR0 hR hEfin hjB
    have h2 := ih (insert j B) hBJ''
    rw [Finset.insert_union] at h2
    rw [Finset.sum_insert hjJ, Finset.union_insert]
    linarith

theorem logInt_univ (hE : MeasurableSet E) : logInt E Finset.univ = 0 := by
  unfold logInt
  rw [setIntegral_congr_fun hE (g := fun _ => (0 : ℝ)) (fun x hx => by
    simp [marg_univ, Set.indicator_of_mem hx])]
  simp

theorem logInt_empty (hE : MeasurableSet E) (hvol : volume E = 1) : logInt E ∅ = 0 := by
  simp [logInt, marg_empty hE, hvol]

theorem sectionVolume_eq (hE : MeasurableSet E) (j : Fin m) (x : ProdSpace d m) :
    sectionVolume E j x = (marg E {j}ᶜ x).toReal := by
  unfold sectionVolume marg
  rw [compl_compl, lmarginal_singleton_indicator hE]

theorem blockMarginal_eq (E : Set (ProdSpace d m)) (i : Fin m) (x : ProdSpace d m) :
    blockMarginal E i (x i) = (marg E {i} x).toReal := by
  unfold blockMarginal marg
  congr 1
  refine lmarginal_congr _ _ fun k hk => ?_
  have : k = i := by simpa using hk
  subst this
  simp

end Bounded

end ProductEntropy

open ProductEntropy

theorem integrableOn_log_sectionVolume {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) :
    IntegrableOn (fun x => Real.log (sectionVolume E i x)) E := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hb
  simp_rw [sectionVolume_eq hE]
  exact integrableOn_log_marg hE hR0 hR _

theorem integrableOn_log_blockMarginal {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) :
    IntegrableOn (fun x => Real.log (blockMarginal E i (x i))) E := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hb
  simp_rw [blockMarginal_eq E i]
  exact integrableOn_log_marg hE hR0 hR _

theorem ae_sectionVolume_pos {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) :
    ∀ᵐ x ∂volume.restrict E, 0 < sectionVolume E i x := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hb
  simp_rw [sectionVolume_eq hE]
  exact ae_marg_pos hE hR0 hR _

theorem ae_blockMarginal_pos {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (i : Fin m) :
    ∀ᵐ x ∂volume.restrict E, 0 < blockMarginal E i (x i) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hb
  simp_rw [blockMarginal_eq E i]
  exact ae_marg_pos hE hR0 hR _

/-- `I_i ≥ 0`. -/
theorem entropy_first {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (hvol : volume E = 1) (i : Fin m) :
    ∫ x in E, (Real.log (blockMarginal E i (x i)) + Real.log (sectionVolume E i x)) ≤ 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hb
  have hEfin : volume E ≠ ∞ := by rw [hvol]; exact ENNReal.one_ne_top
  have h := logInt_step hE hR0 hR hEfin (B := ∅) (j := i) (Finset.notMem_empty i)
  rw [logInt_empty hE hvol, Finset.insert_empty] at h
  simp_rw [sectionVolume_eq hE, blockMarginal_eq E i]
  rw [integral_add (integrableOn_log_marg hE hR0 hR _) (integrableOn_log_marg hE hR0 hR _)]
  unfold logInt at h
  linarith

/-- `I_i ≤ J`, in the form `-∫ p_i log p_i ≤ -∑_{j ≠ i} ∫ v_j log v_j`. -/
theorem entropy_chain {E : Set (ProdSpace d m)} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) (hvol : volume E = 1) (i : Fin m) :
    ∑ j ∈ Finset.univ.erase i, ∫ x in E, Real.log (sectionVolume E j x) ≤
      ∫ x in E, Real.log (blockMarginal E i (x i)) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hb
  have hEfin : volume E ≠ ∞ := by rw [hvol]; exact ENNReal.one_ne_top
  have hdisj : Disjoint ({i} : Finset (Fin m)) (Finset.univ.erase i) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i Finset.univ)
  have h := logInt_telescope hE hR0 hR hEfin (Finset.univ.erase i) {i} hdisj
  rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i), logInt_univ hE,
    sub_zero] at h
  simp_rw [sectionVolume_eq hE, blockMarginal_eq E i]
  exact h

end CubeWulffV2
