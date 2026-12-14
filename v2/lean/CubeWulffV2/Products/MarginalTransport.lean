module

public import CubeWulffV2.Products.Fubini

@[expose] public section

/-! The asymmetry is controlled by the mass of the marginals outside translates of
the factors: `A_K(E) ≤ 2 ∑ τ_i`. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

theorem anisoAsymmetry_le_two_mul_sum_marginalOutside {K : Fin m → Set (Block d)}
    (hK : ∀ i, MeasurableSet (K i)) (hKvol : ∀ i, volume (K i) = 1)
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hvol : volume E = 1) :
    anisoAsymmetry (Set.pi univ K) E ≤ 2 * ∑ i, marginalOutside (K i) E i := by
  have hpoint : ∀ z : ProdSpace d m,
      anisoAsymmetry (Set.pi univ K) E ≤
        2 * ∑ i, ∫ ζ in (z i +ᵥ K i)ᶜ, blockMarginal E i ζ := by
    intro z
    let G : Set (ProdSpace d m) := z +ᵥ Set.pi univ K
    have hKi_meas : ∀ i, MeasurableSet (z i +ᵥ K i) := fun i => by
      have : z i +ᵥ K i = (fun ζ => -z i + ζ) ⁻¹' K i := by
        ext ζ
        exact Set.mem_vadd_set_iff_neg_vadd_mem
      rw [this]
      exact (hK i).preimage (measurable_const_add (-z i))
    have hG_meas : MeasurableSet G := by
      dsimp [G]
      rw [vadd_pi_univ]
      exact MeasurableSet.univ_pi hKi_meas
    have hG_vol : volume G = 1 := by
      dsimp [G]
      rw [measure_vadd, volume_pi_univ_eq_one hKvol]
    have hE_ne : volume E ≠ ∞ := by rw [hvol]; exact ENNReal.one_ne_top
    have hG_ne : volume G ≠ ∞ := by rw [hG_vol]; exact ENNReal.one_ne_top
    have hEG_ne : volume (E ∩ G) ≠ ∞ :=
      ne_top_of_le_ne_top hE_ne (measure_mono inter_subset_left)
    have hEdG_ne : volume (E \ G) ≠ ∞ :=
      ne_top_of_le_ne_top hE_ne (measure_mono sdiff_subset)
    have hGdE_ne : volume (G \ E) ≠ ∞ :=
      ne_top_of_le_ne_top hG_ne (measure_mono sdiff_subset)
    have hsymm_eq : (volume (E ∆ G)).toReal = 2 * (volume (E \ G)).toReal := by
      have h1 : (volume (E ∩ G) + volume (E \ G)).toReal = (volume E).toReal :=
        congrArg ENNReal.toReal (measure_inter_add_sdiff E hG_meas)
      have h2 : (volume (G ∩ E) + volume (G \ E)).toReal = (volume G).toReal :=
        congrArg ENNReal.toReal (measure_inter_add_sdiff G hE)
      have h3 : volume (E ∆ G) = volume (E \ G) + volume (G \ E) := by
        rw [Set.symmDiff_def, measure_union disjoint_sdiff_sdiff (hG_meas.diff hE)]
      have h3' : (volume (E ∆ G)).toReal = (volume (E \ G)).toReal + (volume (G \ E)).toReal := by
        rw [h3, ENNReal.toReal_add hEdG_ne hGdE_ne]
      rw [inter_comm G E] at h2
      rw [ENNReal.toReal_add hEG_ne hEdG_ne, hvol, ENNReal.toReal_one] at h1
      rw [ENNReal.toReal_add hEG_ne hGdE_ne, hG_vol, ENNReal.toReal_one] at h2
      linarith
    have hsub : E \ G ⊆ ⋃ i : Fin m, E ∩ {x | x i ∈ (z i +ᵥ K i)ᶜ} := by
      intro x hx
      rcases hx with ⟨hxE, hxG⟩
      dsimp [G] at hxG
      rw [vadd_pi_univ, mem_univ_pi, not_forall] at hxG
      rcases hxG with ⟨i, hxi⟩
      exact mem_iUnion.2 ⟨i, hxE, hxi⟩
    have hterm_ne : ∀ i : Fin m, volume (E ∩ {x | x i ∈ (z i +ᵥ K i)ᶜ}) ≠ ∞ := fun i =>
      ne_top_of_le_ne_top hE_ne (measure_mono inter_subset_left)
    have hsum_ne : (∑ i : Fin m, volume (E ∩ {x | x i ∈ (z i +ᵥ K i)ᶜ})) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun i _ => hterm_ne i
    have hdiff_le :
        (volume (E \ G)).toReal ≤
          ∑ i : Fin m, ∫ ζ in (z i +ᵥ K i)ᶜ, blockMarginal E i ζ := by
      have hm : volume (E \ G) ≤ ∑ i : Fin m, volume (E ∩ {x | x i ∈ (z i +ᵥ K i)ᶜ}) :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le volume _)
      have hm' := ENNReal.toReal_mono hsum_ne hm
      rw [ENNReal.toReal_sum (fun i _ => hterm_ne i)] at hm'
      refine hm'.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (setIntegral_blockMarginal hE hb i (hKi_meas i).compl).symm
    calc anisoAsymmetry (Set.pi univ K) E
        ≤ (volume (E ∆ G)).toReal := anisoAsymmetry_le (Set.pi univ K) E z
      _ = 2 * (volume (E \ G)).toReal := hsymm_eq
      _ ≤ 2 * ∑ i : Fin m, ∫ ζ in (z i +ᵥ K i)ᶜ, blockMarginal E i ζ := by linarith
  have hdelta : ∀ δ : ℝ, 0 < δ →
      anisoAsymmetry (Set.pi univ K) E ≤
        2 * ∑ i, marginalOutside (K i) E i + 2 * (m : ℝ) * δ := by
    intro δ hδ
    have hex : ∀ i : Fin m,
        ∃ w : Block d, ∫ ζ in (w +ᵥ K i)ᶜ, blockMarginal E i ζ <
          marginalOutside (K i) E i + δ := by
      intro i
      exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hδ)
    choose z hz using hex
    have hsum : ∑ i : Fin m, ∫ ζ in (z i +ᵥ K i)ᶜ, blockMarginal E i ζ ≤
        (∑ i : Fin m, marginalOutside (K i) E i) + (m : ℝ) * δ := by
      calc ∑ i : Fin m, ∫ ζ in (z i +ᵥ K i)ᶜ, blockMarginal E i ζ
          ≤ ∑ i : Fin m, (marginalOutside (K i) E i + δ) :=
            Finset.sum_le_sum fun i _ => (hz i).le
        _ = (∑ i : Fin m, marginalOutside (K i) E i) + (m : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    linarith [hpoint z]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hδ : 0 < ε / (2 * ((m : ℝ) + 1)) := div_pos hε hm_pos
  have hle := hdelta (ε / (2 * ((m : ℝ) + 1))) hδ
  have hmul : 2 * (m : ℝ) * (ε / (2 * ((m : ℝ) + 1))) ≤ ε := by
    have : 2 * (m : ℝ) * (ε / (2 * ((m : ℝ) + 1))) ≤
        2 * ((m : ℝ) + 1) * (ε / (2 * ((m : ℝ) + 1))) := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      linarith
    rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
  linarith

end CubeWulffV2
