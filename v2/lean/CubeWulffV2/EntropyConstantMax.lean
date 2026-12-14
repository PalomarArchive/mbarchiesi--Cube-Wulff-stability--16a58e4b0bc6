module

public import CubeWulffV2.EntropyConstant
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! The constant `b` of equation (5) is an attained maximum, it is the least
admissible constant, and `0.4072 < b ≤ 12/25 < 1/2`. -/

namespace CubeWulffV2

lemma entropyConstant_one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-t) := by
  have hexp : Real.exp (-t) < 1 := by
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
  linarith

lemma entropyConstant_one_sub_exp_neg_lt_one (t : ℝ) :
    1 - Real.exp (-t) < 1 := by
  linarith [Real.exp_pos (-t)]

lemma entropyConstant_ratio_le_self {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-t)) ^ 2 / t ≤ t := by
  rw [div_le_iff₀ ht]
  have hpos : 0 ≤ 1 - Real.exp (-t) := (entropyConstant_one_sub_exp_neg_pos ht).le
  have hle : 1 - Real.exp (-t) ≤ t := by linarith [Real.one_sub_le_exp_neg t]
  nlinarith

lemma entropyConstant_ratio_le_inv {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-t)) ^ 2 / t ≤ 1 / t := by
  rw [div_le_div_iff_of_pos_right ht]
  have hpos : 0 < 1 - Real.exp (-t) := entropyConstant_one_sub_exp_neg_pos ht
  have hlt : 1 - Real.exp (-t) < 1 := entropyConstant_one_sub_exp_neg_lt_one t
  nlinarith

lemma entropyConstant_exp_neg_five_fourths_lt :
    Real.exp (-(5 / 4 : ℝ)) < 100 / 349 := by
  have hsum : (349 : ℝ) / 100 <
      ∑ i ∈ Finset.range 8, ((5 : ℝ) / 4) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (349 : ℝ) / 100 < Real.exp (5 / 4) :=
    hsum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  rw [Real.exp_neg]
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 349 / 100) hexp
  norm_num at hinv
  exact hinv

/-- The supremum defining `b` in (5) is attained. -/
theorem entropyConstant_isGreatest :
    IsGreatest ((fun t : ℝ => (1 - Real.exp (-t)) ^ 2 / t) '' Set.Ioi 0) entropyConstant := by
  let f : ℝ → ℝ := fun t => (1 - Real.exp (-t)) ^ 2 / t
  let δ : ℝ := f 1
  have hδ0 : 0 < δ := by
    dsimp [δ, f]
    have h1 : 0 < 1 - Real.exp (-1) := entropyConstant_one_sub_exp_neg_pos zero_lt_one
    positivity
  have hδ1 : δ < 1 := by
    dsimp [δ, f]
    have hpos : 0 < 1 - Real.exp (-1) := entropyConstant_one_sub_exp_neg_pos zero_lt_one
    have hlt : 1 - Real.exp (-1) < 1 := entropyConstant_one_sub_exp_neg_lt_one 1
    nlinarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc δ (1 / δ) := by
    refine ⟨hδ1.le, ?_⟩
    rw [le_div_iff₀ hδ0]
    linarith
  have hf_cont : ContinuousOn f (Set.Icc δ (1 / δ)) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow 2).continuousOn
    · intro t ht
      exact ne_of_gt (lt_of_lt_of_le hδ0 ht.1)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨1, h1_mem⟩ hf_cont
  have hδ_le : δ ≤ f t₀ := isMaxOn_iff.mp ht₀_max 1 h1_mem
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hδ0 ht₀_mem.1
  have h_all : ∀ t : ℝ, 0 < t → f t ≤ f t₀ := by
    intro t ht
    by_cases h1 : t < δ
    · exact (entropyConstant_ratio_le_self ht).trans (h1.le.trans hδ_le)
    · by_cases h2 : 1 / δ < t
      · have hinv : 1 / t < δ := by
          rw [div_lt_iff₀ ht]
          have := (div_lt_iff₀ hδ0).mp h2
          linarith
        exact (entropyConstant_ratio_le_inv ht).trans (hinv.le.trans hδ_le)
      · exact isMaxOn_iff.mp ht₀_max t ⟨le_of_not_gt h1, le_of_not_gt h2⟩
  have h_greatest : IsGreatest (f '' Set.Ioi 0) (f t₀) := by
    refine ⟨⟨t₀, ht₀_pos, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact h_all t ht
  have h_sup : entropyConstant = f t₀ := by
    unfold entropyConstant
    exact h_greatest.csSup_eq
  rwa [h_sup]

/-- The constant `b` of (5) is admissible. -/
theorem entropyConstantBound_entropyConstant : EntropyConstantBound entropyConstant := by
  intro t ht
  exact (div_le_iff₀ ht).mp (entropyConstant_isGreatest.2 ⟨t, ht, rfl⟩)

/-- The constant `b` of (5) is the least admissible constant. -/
theorem entropyConstant_le {b : ℝ} (hb : EntropyConstantBound b) : entropyConstant ≤ b := by
  rcases entropyConstant_isGreatest.1 with ⟨t, ht, hft⟩
  rw [← hft, div_le_iff₀ ht]
  exact hb t ht

theorem entropyConstant_le_twelve_twentyFifths : entropyConstant ≤ 12 / 25 := by
  exact entropyConstant_le entropyConstantBound_twelve_twentyFifths

theorem entropyConstant_lt_half : entropyConstant < 1 / 2 := by
  linarith [entropyConstant_le_twelve_twentyFifths]

/-- The explicit lower bound `0.4072 < b`, obtained by evaluating the ratio at `5/4`. -/
theorem entropyConstant_gt : (4072 : ℝ) / 10000 < entropyConstant := by
  have hexp : Real.exp (-(5 / 4 : ℝ)) < 100 / 349 := entropyConstant_exp_neg_five_fourths_lt
  have hsub : (249 : ℝ) / 349 < 1 - Real.exp (-(5 / 4 : ℝ)) := by linarith
  have hsq : (62001 : ℝ) / 121801 < (1 - Real.exp (-(5 / 4 : ℝ))) ^ 2 := by nlinarith
  have hdiv : (4072 : ℝ) / 10000 < (1 - Real.exp (-(5 / 4 : ℝ))) ^ 2 / (5 / 4) := by linarith
  exact hdiv.trans_le (entropyConstant_isGreatest.2 ⟨5 / 4, by norm_num, rfl⟩)

end CubeWulffV2
