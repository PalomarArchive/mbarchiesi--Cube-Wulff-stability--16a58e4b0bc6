module

public import CubeWulff.Scalar
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! The maximal-section estimate at the level of the exact layer data.
It will be instantiated by the actual horizontal/vertical grid decomposition. -/

namespace CubeWulff

theorem maximal_section_deficit_bound {ι : Type*} (s : Finset ι)
    (h p q : ι → ℝ) {m : ℕ} (hm : 1 ≤ m) {M Pv : ℝ}
    (_hM : 0 < M) (hh : ∀ j ∈ s, 0 ≤ h j)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hq : ∀ j ∈ s, 0 ≤ q j)
    (hpM : ∀ j ∈ s, p j ≤ M)
    (hmass : ∑ j ∈ s, h j * p j = 1) (hPv : M ≤ Pv)
    (hbase : ∀ j ∈ s, 0 < p j →
      (m : ℝ) * p j ^ (1 - (m : ℝ)⁻¹) ≤ q j) :
    g m M ≤ (∑ j ∈ s, h j * q j) + Pv - ((m : ℝ) + 1) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hterm : ∀ j ∈ s, (m : ℝ) * M ^ (-(m : ℝ)⁻¹) * p j ≤ q j := by
    intro j hj
    by_cases hpj : p j = 0
    · simpa [hpj] using hq j hj
    · have hpjpos : 0 < p j := lt_of_le_of_ne (hp j hj) (Ne.symm hpj)
      have hmono := Real.rpow_le_rpow_of_nonpos hpjpos (hpM j hj)
        (neg_nonpos.mpr (inv_nonneg.mpr hmR.le))
      have hmul := mul_le_mul_of_nonneg_left hmono
        (show 0 ≤ (m : ℝ) * p j by positivity)
      have hpower : p j ^ (1 - (m : ℝ)⁻¹) =
          p j * p j ^ (-(m : ℝ)⁻¹) := by
        rw [sub_eq_add_neg, Real.rpow_add hpjpos, Real.rpow_one]
      have hb := hbase j hj hpjpos
      rw [hpower] at hb
      nlinarith [hb]
  have hsum : (m : ℝ) * M ^ (-(m : ℝ)⁻¹) ≤ ∑ j ∈ s, h j * q j := by
    calc
      (m : ℝ) * M ^ (-(m : ℝ)⁻¹) =
          (m : ℝ) * M ^ (-(m : ℝ)⁻¹) * (∑ j ∈ s, h j * p j) := by rw [hmass, mul_one]
      _ = ∑ j ∈ s, h j * ((m : ℝ) * M ^ (-(m : ℝ)⁻¹) * p j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ j ∈ s, h j * q j :=
        Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (hh j hj))
  unfold g
  simp only [neg_div, one_div]
  linarith

end CubeWulff
