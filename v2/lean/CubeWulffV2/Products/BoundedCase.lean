module

public import CubeWulffV2.Products.BlockSplit
public import CubeWulffV2.Products.MarginalTransport
public import CubeWulffV2.Products.BlockEstimate
public import CubeWulffV2.Products.ProductsAlgebra

@[expose] public section

/-! Step 1 of the proof of Theorem 3: the inequality (45) for bounded sets. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

theorem setIntegral_sqrt_le_sqrt_setIntegral {E : Set (ProdSpace d m)}
    (hvol : volume E = 1) {g : ProdSpace d m → ℝ}
    (hg_int : IntegrableOn g E) (hg_nn : ∀ᵐ x ∂volume.restrict E, 0 ≤ g x) :
    ∫ x in E, Real.sqrt (g x) ≤ Real.sqrt (∫ x in E, g x) := by
  by_cases h_int : IntegrableOn (fun x => Real.sqrt (g x)) E
  · apply Real.le_sqrt_of_sq_le
    set I := ∫ x in E, Real.sqrt (g x)
    set B := ∫ x in E, g x
    have h_ae : (fun x => 2 * I * Real.sqrt (g x)) ≤ᵐ[volume.restrict E]
        (fun x => I ^ 2 + g x) := by
      filter_upwards [hg_nn] with x hx
      have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hx
      have h0 : 0 ≤ (I - Real.sqrt (g x)) ^ 2 := sq_nonneg _
      linarith
    have h_int_lhs : IntegrableOn (fun x => 2 * I * Real.sqrt (g x)) E :=
      h_int.const_mul (2 * I)
    have h_int_const : IntegrableOn (fun _ : ProdSpace d m => I ^ 2) E :=
      integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top)
    have h_int_rhs : IntegrableOn (fun x => I ^ 2 + g x) E :=
      h_int_const.add hg_int
    have h_le := integral_mono_ae h_int_lhs h_int_rhs h_ae
    have h_lhs : (∫ x in E, 2 * I * Real.sqrt (g x)) = 2 * I * I :=
      integral_const_mul (2 * I) _
    have h_rhs : (∫ x in E, (I ^ 2 + g x)) = I ^ 2 + B := by
      rw [integral_add h_int_const hg_int, setIntegral_const, Measure.real, hvol,
        ENNReal.toReal_one, one_smul]
    linarith
  · change Integrable (fun x => Real.sqrt (g x)) (volume.restrict E) → False at h_int
    rw [integral_undef h_int]
    exact Real.sqrt_nonneg _

theorem sum_sqrt_le_sqrt_mul_sum (hm : 1 ≤ m) {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ b i) :
    ∑ i, Real.sqrt (b i) ≤ Real.sqrt ((m : ℝ) * ∑ i, b i) := by
  apply Real.le_sqrt_of_sq_le
  set S := ∑ i, Real.sqrt (b i)
  set B := ∑ i, b i
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h_term : ∀ i : Fin m, 2 * (m : ℝ) * S * Real.sqrt (b i) ≤ S ^ 2 + (m : ℝ) ^ 2 * b i := by
    intro i
    have hsq : (m : ℝ) ^ 2 * Real.sqrt (b i) ^ 2 = (m : ℝ) ^ 2 * b i := by
      rw [Real.sq_sqrt (hb i)]
    have h0 : 0 ≤ (S - (m : ℝ) * Real.sqrt (b i)) ^ 2 := sq_nonneg _
    linarith
  have h_sum : ∑ i : Fin m, 2 * (m : ℝ) * S * Real.sqrt (b i) ≤
      ∑ i : Fin m, (S ^ 2 + (m : ℝ) ^ 2 * b i) :=
    Finset.sum_le_sum fun i _ => h_term i
  have h_lhs : ∑ i : Fin m, 2 * (m : ℝ) * S * Real.sqrt (b i) = 2 * (m : ℝ) * S ^ 2 := by
    rw [← Finset.mul_sum]
    change 2 * (m : ℝ) * S * S = 2 * (m : ℝ) * S ^ 2
    ring
  have h_rhs : ∑ i : Fin m, (S ^ 2 + (m : ℝ) ^ 2 * b i) =
      (m : ℝ) * S ^ 2 + (m : ℝ) ^ 2 * B := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [h_lhs, h_rhs] at h_sum
  have h_mul : (m : ℝ) * S ^ 2 ≤ (m : ℝ) * ((m : ℝ) * B) := by linarith
  exact le_of_mul_le_mul_left h_mul hm_pos

theorem products_stability_of_bounded (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hW : QuantitativeWulff d (fmpConstant d)) {K : Fin m → Set (Block d)}
    (hK : ∀ i, IsWulffShape (K i)) (hKvol : ∀ i, volume (K i) = 1)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hvol : volume E = 1) (hP : anisoPerimeter (Set.pi univ K) E ≠ ∞) :
    productConstant d / ((d : ℝ) * m) ^ 2 * anisoAsymmetry (Set.pi univ K) E ^ 2 ≤
      (anisoPerimeter (Set.pi univ K) E).toReal / ((d : ℝ) * m) - 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hK0 : ∀ i, (0 : Block d) ∈ closure (K i) := fun i => (hK i).zero_mem_closure
  have hP_eq : anisoPerimeter (Set.pi univ K) E = ∑ i, blockPerimeter (K i) i E :=
    anisoPerimeter_pi_eq_sum_blockPerimeter hK0 E
  have hS_le : ∀ i, slicedPerimeter (K i) i E ≤ blockPerimeter (K i) i E :=
    fun i => slicedPerimeter_le_blockPerimeter (hK i) i hE hb
  have hB_ne_top : ∀ i, blockPerimeter (K i) i E ≠ ∞ := by
    intro i
    refine ne_top_of_le_ne_top hP ?_
    rw [hP_eq]
    exact Finset.single_le_sum (f := fun j => blockPerimeter (K j) j E) (fun _ _ => by simp) (Finset.mem_univ i)
  have hS_ne_top : ∀ i, slicedPerimeter (K i) i E ≠ ∞ :=
    fun i => ne_top_of_le_ne_top (hB_ne_top i) (hS_le i)
  set R : ℝ := ∑ i, (slicedPerimeter (K i) i E).toReal
  have hR_le : R ≤ (anisoPerimeter (Set.pi univ K) E).toReal := by
    have h_sum_le : ∑ i, slicedPerimeter (K i) i E ≤ anisoPerimeter (Set.pi univ K) E := by
      rw [hP_eq]
      exact Finset.sum_le_sum fun i _ => hS_le i
    calc R = (∑ i, slicedPerimeter (K i) i E).toReal :=
          (ENNReal.toReal_sum fun i _ => hS_ne_top i).symm
      _ ≤ (anisoPerimeter (Set.pi univ K) E).toReal := ENNReal.toReal_mono hP h_sum_le
  set ℓ : Fin m → ℝ := fun i => ∫ x in E, Real.log (sectionVolume E i x)
  set π : Fin m → ℝ := fun i => ∫ x in E, Real.log (blockMarginal E i (x i))
  set J : ℝ := -∑ i, ℓ i
  set I : Fin m → ℝ := fun i =>
    -(∫ x in E, (Real.log (blockMarginal E i (x i)) + Real.log (sectionVolume E i x)))
  have hI_eq : ∀ i, I i = -(π i + ℓ i) := by
    intro i
    dsimp [I, π, ℓ]
    rw [integral_add (integrableOn_log_blockMarginal hE hb i)
      (integrableOn_log_sectionVolume hE hb i)]
  have hI_nonneg : ∀ i, 0 ≤ I i := by
    intro i
    have := entropy_first hE hb hvol i
    dsimp [I]; linarith
  have hI_le_J : ∀ i, I i ≤ J := by
    intro i
    have h_chain : ∑ j ∈ Finset.univ.erase i, ℓ j ≤ π i := entropy_chain hE hb hvol i
    have h_sum : ℓ i + ∑ j ∈ Finset.univ.erase i, ℓ j = ∑ j, ℓ j :=
      Finset.add_sum_erase Finset.univ ℓ (Finset.mem_univ i)
    have hI' := hI_eq i
    have hJ' : J = -∑ j, ℓ j := rfl
    linarith
  have hJ_nonneg : 0 ≤ J := by
    let i₀ : Fin m := ⟨0, by omega⟩
    exact (hI_nonneg i₀).trans (hI_le_J i₀)
  have h_sum_I : ∑ i, I i ≤ (m : ℝ) * J := by
    calc ∑ i, I i ≤ ∑ _i : Fin m, J := Finset.sum_le_sum fun i _ => hI_le_J i
      _ = (m : ℝ) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set b : Fin m → ℝ := fun i => ∫ x in E, sectionDeficit (K i) E i x
  have hb_nonneg : ∀ i, 0 ≤ b i :=
    fun i => integral_nonneg_of_ae
      (ae_sectionDeficit_nonneg hd hW (hK i) (hKvol i) i hE hb (hS_ne_top i))
  have hb_eq : ∀ i, (d : ℝ) * b i =
      (slicedPerimeter (K i) i E).toReal - (d : ℝ) + ℓ i := by
    intro i
    have h_id := integral_sectionDeficit hd (hK0 i) i hE hb (hS_ne_top i)
    rw [hvol, ENNReal.toReal_one] at h_id
    change b i = (slicedPerimeter (K i) i E).toReal / (d : ℝ) - 1 + ℓ i / (d : ℝ) at h_id
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    calc (d : ℝ) * b i
        = (d : ℝ) * ((slicedPerimeter (K i) i E).toReal / (d : ℝ) - 1 + ℓ i / (d : ℝ)) := by
          rw [h_id]
      _ = (slicedPerimeter (K i) i E).toReal - (d : ℝ) + ℓ i := by
          field_simp [hd_ne]
  set D₁ : ℝ := R - (d : ℝ) * m
  set D : ℝ := (anisoPerimeter (Set.pi univ K) E).toReal - (d : ℝ) * m
  have hD₁_le_D : D₁ ≤ D := by dsimp [D₁, D]; linarith
  have h_d_sum_b : (d : ℝ) * ∑ i, b i = D₁ - J := by
    rw [Finset.mul_sum]
    calc ∑ i, (d : ℝ) * b i
        = ∑ i, ((slicedPerimeter (K i) i E).toReal - (d : ℝ) + ℓ i) :=
          Finset.sum_congr rfl fun i _ => hb_eq i
      _ = (∑ i, (slicedPerimeter (K i) i E).toReal - ∑ _i : Fin m, (d : ℝ)) + ∑ i, ℓ i := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = R - (m : ℝ) * (d : ℝ) + ∑ i, ℓ i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = D₁ - J := by dsimp [D₁, J]; ring
  have h_sum_b_nonneg : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb_nonneg i
  have hJD₁ : J ≤ D₁ := by
    have : 0 ≤ (d : ℝ) * ∑ i, b i := mul_nonneg hd_pos.le h_sum_b_nonneg
    linarith
  have h_sum_b : ∑ i, b i = (D₁ - J) / (d : ℝ) := by
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    rw [eq_div_iff hd_ne, mul_comm, h_d_sum_b]
  have h_block : ∀ i, tiltConstant * marginalOutside (K i) E i ≤
      I i + fitConstant d * Real.sqrt (b i) := by
    intro i
    have h_est := block_estimate hd hW (hK i) (hKvol i) i hE hb hvol (hS_ne_top i)
    have h_sqrt := setIntegral_sqrt_le_sqrt_setIntegral hvol
      (integrableOn_sectionDeficit hd (hK0 i) i hE hb (hS_ne_top i))
      (ae_sectionDeficit_nonneg hd hW (hK i) (hKvol i) i hE hb (hS_ne_top i))
    have h_fit : 0 ≤ fitConstant d := by linarith [one_le_fitConstant d]
    calc tiltConstant * marginalOutside (K i) E i
        ≤ I i + fitConstant d * ∫ x in E, Real.sqrt (sectionDeficit (K i) E i x) := h_est
      _ ≤ I i + fitConstant d * Real.sqrt (b i) :=
          by have := mul_le_mul_of_nonneg_left h_sqrt h_fit; linarith
  have h_sum_block : tiltConstant * ∑ i, marginalOutside (K i) E i ≤
      (m : ℝ) * J + fitConstant d * Real.sqrt ((m : ℝ) * (D₁ - J) / (d : ℝ)) := by
    have h1 : tiltConstant * ∑ i, marginalOutside (K i) E i ≤
        (∑ i, I i) + fitConstant d * ∑ i, Real.sqrt (b i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => h_block i
    have h2 : ∑ i, Real.sqrt (b i) ≤ Real.sqrt ((m : ℝ) * (D₁ - J) / (d : ℝ)) := by
      calc ∑ i, Real.sqrt (b i)
          ≤ Real.sqrt ((m : ℝ) * ∑ i, b i) := sum_sqrt_le_sqrt_mul_sum hm hb_nonneg
        _ = Real.sqrt ((m : ℝ) * (D₁ - J) / (d : ℝ)) := by
            rw [h_sum_b, mul_div_assoc]
    have h_fit : 0 ≤ fitConstant d := by linarith [one_le_fitConstant d]
    calc tiltConstant * ∑ i, marginalOutside (K i) E i
        ≤ (∑ i, I i) + fitConstant d * ∑ i, Real.sqrt (b i) := h1
      _ ≤ (m : ℝ) * J + fitConstant d * Real.sqrt ((m : ℝ) * (D₁ - J) / (d : ℝ)) :=
          add_le_add h_sum_I (mul_le_mul_of_nonneg_left h2 h_fit)
  have h_asym_le : anisoAsymmetry (Set.pi univ K) E ≤
      2 * ∑ i, marginalOutside (K i) E i :=
    anisoAsymmetry_le_two_mul_sum_marginalOutside
      (fun i => (hK i).measurableSet) hKvol hE hb hvol
  have h_tilt_asym : tiltConstant / 2 * anisoAsymmetry (Set.pi univ K) E ≤
      (m : ℝ) * J + fitConstant d * Real.sqrt ((m : ℝ) * (D₁ - J) / (d : ℝ)) := by
    have ht : 0 ≤ tiltConstant / 2 := div_nonneg tiltConstant_pos.le zero_le_two
    have h_mul := mul_le_mul_of_nonneg_left h_asym_le ht
    linarith
  have hA0 : 0 ≤ anisoAsymmetry (Set.pi univ K) E := anisoAsymmetry_nonneg _ _
  have hA2 : anisoAsymmetry (Set.pi univ K) E ≤ 2 :=
    anisoAsymmetry_le_two (volume_pi_univ_eq_one hKvol) hvol
  have h_alg := products_algebra hd hm hA0 hA2 hJ_nonneg hJD₁ hD₁_le_D h_tilt_asym
  have hN_ne : (d : ℝ) * m ≠ 0 := (mul_pos hd_pos hm_pos).ne'
  have hD_div : D / ((d : ℝ) * m) =
      (anisoPerimeter (Set.pi univ K) E).toReal / ((d : ℝ) * m) - 1 := by
    dsimp [D]
    rw [sub_div, div_self hN_ne]
  rwa [hD_div] at h_alg

end CubeWulffV2
