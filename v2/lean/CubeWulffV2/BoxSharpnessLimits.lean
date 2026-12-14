module

public import CubeWulffV2.CenteredBoxPerimeter
public import CubeWulffV2.GeometricSharpness
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace CubeWulffV2

open Asymptotics Filter
open scoped Topology

/-- The exact deficit of the positive-parameter bipartite box. -/
theorem deficit_bipartiteBoxPos_eq (p q : ℕ) (ε : ℝ) :
    deficit (bipartiteBoxPos p q ε) = bipartiteBoxDeficitPos p q ε := by
  unfold deficit bipartiteBoxPos bipartiteBoxDeficitPos
  rw [perimeter_centeredBox_eq_sum_inv _ _ (bipartiteLengths_pos p q _ _)
    (bipartiteLengths_prod p q _ _ (by ring)), bipartiteLengths_sum_inv, neg_neg]
  push_cast
  rfl

private theorem exp_mul_sub_quadratic_isBigO (a : ℝ) :
    (fun ε => Real.exp (a * ε) - (1 + a * ε + a ^ 2 * ε ^ 2 / 2)) =O[𝓝 0]
      (fun ε => ε ^ 3) := by
  have ht : Tendsto (fun ε : ℝ => a * ε) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
  have h := (Real.exp_sub_sum_range_isBigO_pow 3).comp_tendsto ht
  apply (h.congr_right (g₂ := fun ε => a ^ 3 * ε ^ 3) (fun ε => by simp [mul_pow])).trans
    ((isBigO_refl (fun ε : ℝ => ε ^ 3) (𝓝 0)).const_mul_left _)
    |>.congr_left
  intro ε
  simp only [Function.comp_apply]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

/-- The quadratic deficit term, with an explicit cubic order for the remainder. -/
theorem bipartiteBoxDeficitPos_sub_quadratic_isBigO (p q : ℕ) :
    (fun ε => bipartiteBoxDeficitPos p q ε -
      ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)) / 2) * ε ^ 2) =O[𝓝 0]
      (fun ε => ε ^ 3) := by
  have hp := (exp_mul_sub_quadratic_isBigO (-(q : ℝ))).const_mul_left (p : ℝ)
  have hq := (exp_mul_sub_quadratic_isBigO (p : ℝ)).const_mul_left (q : ℝ)
  refine (hp.add hq).congr_left fun ε => ?_
  simp only [bipartiteBoxDeficitPos, neg_mul]
  ring

theorem bipartiteBoxDeficitPos_div_sq_tendsto (p q : ℕ) :
    Tendsto (fun ε => bipartiteBoxDeficitPos p q ε / ε ^ 2) (𝓝[>] 0)
      (𝓝 ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)) / 2)) := by
  let c := ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)) / 2)
  have hl := (bipartiteBoxDeficitPos_sub_quadratic_isBigO p q).trans_isLittleO
    (isLittleO_pow_pow (by norm_num : 2 < 3))
  have ht := (hl.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_add c
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  change c + (bipartiteBoxDeficitPos p q ε - c * ε ^ 2) / ε ^ 2 =
    bipartiteBoxDeficitPos p q ε / ε ^ 2
  field_simp [hpos.ne']
  ring

private theorem bipartiteBoxPos_asymmetry_div_tendsto (p q : ℕ) :
    Tendsto (fun ε => alpha (p + q) (bipartiteBoxPos p q ε) / ε)
      (𝓝[>] 0) (𝓝 (2 * (p : ℝ) * (q : ℝ))) := by
  have ht := (exp_slope_right (-((p : ℝ) * (q : ℝ)))).const_mul (-2 : ℝ)
  rw [show (-2 : ℝ) * (-(p * q : ℝ)) = 2 * (p : ℝ) * (q : ℝ) by ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [alpha_bipartiteBoxPos p q ε hε, bipartiteBoxAsymmetry]
  ring

/-- The limit of the actual asymmetry squared divided by the actual deficit for a single
bipartite box family with both groups of sides nonempty. -/
theorem bipartiteBoxPos_asymmetry_sq_div_deficit_tendsto (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun ε => alpha (p + q) (bipartiteBoxPos p q ε) ^ 2 / deficit (bipartiteBoxPos p q ε))
      (𝓝[>] 0) (𝓝 (8 * (p : ℝ) * (q : ℝ) / ((p : ℝ) + (q : ℝ)))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht := ((bipartiteBoxPos_asymmetry_div_tendsto p q).pow 2).div
    (bipartiteBoxDeficitPos_div_sq_tendsto p q) (by positivity)
  rw [show (2 * (p : ℝ) * (q : ℝ)) ^ 2 /
      ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)) / 2) =
        8 * (p : ℝ) * (q : ℝ) / ((p : ℝ) + (q : ℝ)) by field_simp; norm_num] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  simp [deficit_bipartiteBoxPos_eq, div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hpos.ne')]

/-- In even dimension the paper uses unscaled logarithmic side lengths `±ε`. -/
theorem evenBox_asymmetry_sq_div_deficit_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun ε =>
      let R := centeredBox (k + k) (bipartiteLengths k k ε (-ε))
      alpha (k + k) R ^ 2 / deficit R)
      (𝓝[>] 0) (𝓝 (2 * ((k + k : ℕ) : ℝ))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hscale : Tendsto (fun ε : ℝ => ε / (k : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const (k : ℝ)
        |>.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_pos hε hk'
  have ht := (bipartiteBoxPos_asymmetry_sq_div_deficit_tendsto k k hk hk).comp hscale
  rw [show 8 * (k : ℝ) * (k : ℝ) / ((k : ℝ) + (k : ℝ)) =
    2 * ((k + k : ℕ) : ℝ) by push_cast; field_simp; norm_num] at ht
  have hcancel (ε : ℝ) : (k : ℝ) * (ε / k) = ε := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hk'.ne']
  simpa [Function.comp_def, bipartiteBoxPos, hcancel] using ht

/-- In odd dimension the paper's groups have sizes `k` and `k + 1`. -/
theorem oddBox_asymmetry_sq_div_deficit_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun ε =>
      alpha (k + (k + 1)) (bipartiteBoxPos k (k + 1) ε) ^ 2 /
        deficit (bipartiteBoxPos k (k + 1) ε))
      (𝓝[>] 0) (𝓝 (2 * (((k + (k + 1) : ℕ) : ℝ) ^ 2 - 1) / (k + (k + 1) : ℕ))) := by
  convert bipartiteBoxPos_asymmetry_sq_div_deficit_tendsto k (k + 1) hk (by omega) using 1
  congr 1
  push_cast
  ring

end CubeWulffV2
