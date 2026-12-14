module

public import CubeWulffV2.RunBasics
public import CubeWulffV2.DiscretePinsker

@[expose] public section

/-! Lemma 2 on a rectangular grid: the bound (28) on the excess length of the runs. -/

namespace CubeWulffV2

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

private lemma max_one_sub_one_div_le {L a : ℝ} (hL : 0 < L) (ha : 1 ≤ a) :
    max (1 - 1 / L) 0 ≤ max (1 - 1 / (a * L)) 0 := by
  apply max_le_max_right 0
  linarith [one_div_le_one_div_of_le hL (le_mul_of_one_le_left hL.le ha)]

/-- Lemma 2, equation (28): `w² ≤ (n / 2) (D - H)`. -/
theorem excess_sq_le (A : Finset G.Index) (hA : ∑ c ∈ A, G.cellMass c = 1) (hn : 0 < n)
    (hD : 0 ≤ G.gridDeficit A) :
    G.excess A ^ 2 ≤ (n : ℝ) / 2 * (G.gridDeficit A - G.entropyH A) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  let s : Finset (Fin n × G.Index) := Finset.univ ×ˢ A
  let abar : ℝ := (∑ i : Fin n, G.runArea A i) / n
  let w : Fin n × G.Index → ℝ := fun k => G.cellMass k.2 / n
  let f : Fin n × G.Index → ℝ := fun k => 1 / (abar * G.runLength A k.2 k.1)
  have hsumM : ∑ i : Fin n, G.runArea A i = G.gridDeficit A + n := by
    unfold gridDeficit
    ring
  have habar_sub_one : abar - 1 = G.gridDeficit A / n := by
    dsimp [abar]
    rw [hsumM]
    field_simp
    ring
  have habar_ge_one : 1 ≤ abar := by
    have : 0 ≤ G.gridDeficit A / n := div_nonneg hD hnR.le
    linarith
  have habar_pos : 0 < abar := lt_of_lt_of_le one_pos habar_ge_one
  have hnabar : (n : ℝ) * abar = ∑ i : Fin n, G.runArea A i := by
    dsimp [abar]
    field_simp
  have hw : ∀ k ∈ s, 0 ≤ w k := fun k _ => div_nonneg (G.cellMass_nonneg k.2) hnR.le
  have hw1 : ∑ k ∈ s, w k = 1 := by
    dsimp [s, w]
    rw [Finset.sum_product]
    simp_rw [← Finset.sum_div, hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hf : ∀ k ∈ s, 0 < f k := by
    intro k hk
    have hkA : k.2 ∈ A := (Finset.mem_product.mp hk).2
    exact one_div_pos.mpr (mul_pos habar_pos (G.runLength_pos hkA k.1))
  have hf1 : ∑ k ∈ s, w k * f k = 1 := by
    have hM_pos : 0 < ∑ i : Fin n, G.runArea A i := by linarith
    dsimp [s, w, f]
    rw [Finset.sum_product]
    have hterm : ∀ (i : Fin n) (c : G.Index),
        G.cellMass c / (n : ℝ) * (1 / (abar * G.runLength A c i)) =
          (G.cellMass c / G.runLength A c i) / ((n : ℝ) * abar) := by
      intro i c
      simp only [div_eq_mul_inv, mul_inv, one_mul]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    change (∑ i : Fin n, G.runArea A i) / ((n : ℝ) * abar) = 1
    rw [hnabar, div_self hM_pos.ne']
  have hPinsker := discretePinsker s w f hw hw1 hf hf1
  have hexcess_div : G.excess A / n =
      ∑ k ∈ s, w k * max (1 - 1 / G.runLength A k.2 k.1) 0 := by
    unfold excess
    dsimp [s, w]
    rw [Finset.sum_product, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hLHS_le : G.excess A / n ≤ ∑ k ∈ s, w k * max (1 - f k) 0 := by
    rw [hexcess_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkA : k.2 ∈ A := (Finset.mem_product.mp hk).2
    exact mul_le_mul_of_nonneg_left
      (max_one_sub_one_div_le (G.runLength_pos hkA k.1) habar_ge_one)
      (hw k hk)
  have hLHS : (G.excess A / n) ^ 2 ≤ (∑ k ∈ s, w k * max (1 - f k) 0) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (G.excess_nonneg A) hnR.le) hLHS_le 2
  have hRHS_eq : ∑ k ∈ s, w k * Real.log (1 / f k) = Real.log abar - G.entropyH A / n := by
    have hcongr : ∀ k ∈ s, w k * Real.log (1 / f k) =
        w k * Real.log abar + w k * Real.log (G.runLength A k.2 k.1) := by
      intro k hk
      have hkA : k.2 ∈ A := (Finset.mem_product.mp hk).2
      have hL : 0 < G.runLength A k.2 k.1 := G.runLength_pos hkA k.1
      dsimp [f]
      rw [one_div_one_div, Real.log_mul habar_pos.ne' hL.ne', mul_add]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    have hH : ∑ k ∈ s, w k * Real.log (G.runLength A k.2 k.1) = -G.entropyH A / n := by
      unfold entropyH
      dsimp [s, w]
      rw [Finset.sum_product, neg_neg, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hH]
    ring
  have hlog : Real.log abar ≤ G.gridDeficit A / n :=
    (Real.log_le_sub_one_of_pos habar_pos).trans_eq habar_sub_one
  have hRHS : (1 / 2) * ∑ k ∈ s, w k * Real.log (1 / f k) ≤
      (1 / 2) * ((G.gridDeficit A - G.entropyH A) / n) := by
    rw [hRHS_eq, sub_div]
    linarith
  have hcomb : (G.excess A / n) ^ 2 ≤ (1 / 2) * ((G.gridDeficit A - G.entropyH A) / n) :=
    hLHS.trans (hPinsker.trans hRHS)
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (n : ℝ))
  have heq1 : (n : ℝ) ^ 2 * (G.excess A / n) ^ 2 = G.excess A ^ 2 := by
    field_simp
  have heq2 : (n : ℝ) ^ 2 * ((1 / 2) * ((G.gridDeficit A - G.entropyH A) / n)) =
      (n : ℝ) / 2 * (G.gridDeficit A - G.entropyH A) := by
    field_simp
  linarith

end RectangularGrid

end CubeWulffV2
