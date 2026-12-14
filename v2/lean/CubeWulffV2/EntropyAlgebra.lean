module

public import CubeWulffV2.Target
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! The scalar part of the proof of Proposition 2: from the estimates of Lemmas 1–3
to the two bounds (33) and (34). -/

namespace CubeWulffV2

lemma entropyConstantBound_nonneg {b : ℝ} (hb : EntropyConstantBound b) : 0 ≤ b := by
  have h := hb 1 zero_lt_one
  have hsq : 0 ≤ (1 - Real.exp (-1)) ^ 2 := sq_nonneg _
  linarith

lemma entropyConstantBound_apply_of_nonneg {b t : ℝ}
    (hb : EntropyConstantBound b) (ht : 0 ≤ t) :
    (1 - Real.exp (-t)) ^ 2 ≤ b * t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · exact hb t hpos

lemma one_sub_exp_neg_sq_le {s : ℝ} (hs : 0 ≤ s) :
    (1 - Real.exp (-s)) ^ 2 ≤ s / 2 * (1 - Real.exp (-s) ^ 2) := by
  have hu : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs)
  have hlog : 2 * (Real.exp s - 1) / (Real.exp s - 1 + 2) ≤ s := by
    have h := Real.le_log_one_add_of_nonneg hu
    have h1 : 1 + (Real.exp s - 1) = Real.exp s := by ring
    rwa [h1, Real.log_exp] at h
  have hlin : 2 * (Real.exp s - 1) ≤ s * (Real.exp s + 1) := by
    have hpos : 0 < Real.exp s - 1 + 2 := by linarith
    have h := (div_le_iff₀ hpos).mp hlog
    linarith
  have hprod : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : 1 - Real.exp (-s) ≤ s / 2 * (1 + Real.exp (-s)) := by
    have hmul := mul_le_mul_of_nonneg_left hlin
      (div_nonneg (Real.exp_nonneg (-s)) zero_le_two)
    calc
      1 - Real.exp (-s) = Real.exp (-s) * Real.exp s - Real.exp (-s) := by rw [hprod]
      _ = Real.exp (-s) / 2 * (2 * (Real.exp s - 1)) := by ring
      _ ≤ Real.exp (-s) / 2 * (s * (Real.exp s + 1)) := hmul
      _ = s / 2 * (Real.exp (-s) * Real.exp s + Real.exp (-s)) := by ring
      _ = s / 2 * (1 + Real.exp (-s)) := by rw [hprod]
  have hnonneg : 0 ≤ 1 - Real.exp (-s) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  calc
    (1 - Real.exp (-s)) ^ 2 = (1 - Real.exp (-s)) * (1 - Real.exp (-s)) := sq _
    _ ≤ (1 - Real.exp (-s)) * (s / 2 * (1 + Real.exp (-s))) :=
      mul_le_mul_of_nonneg_left h1 hnonneg
    _ = s / 2 * (1 - Real.exp (-s) ^ 2) := by ring

lemma cauchy_schwarz_two (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  have h : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 := by
    ring
  linarith [sq_nonneg (a * d - b * c)]

lemma sq_add_le_of_sq_le {x y p q u v : ℝ}
    (hxy : 0 ≤ x + y) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x ^ 2 ≤ p * u) (hy : y ^ 2 ≤ q * v) :
    (x + y) ^ 2 ≤ (p + q) * (u + v) := by
  have hx' : x ≤ Real.sqrt p * Real.sqrt u := by
    simpa [Real.sqrt_mul hp] using Real.le_sqrt_of_sq_le hx
  have hy' : y ≤ Real.sqrt q * Real.sqrt v := by
    simpa [Real.sqrt_mul hq] using Real.le_sqrt_of_sq_le hy
  calc
    (x + y) ^ 2 ≤ (Real.sqrt p * Real.sqrt u + Real.sqrt q * Real.sqrt v) ^ 2 :=
      pow_le_pow_left₀ hxy (add_le_add hx' hy') 2
    _ ≤ (Real.sqrt p ^ 2 + Real.sqrt q ^ 2) * (Real.sqrt u ^ 2 + Real.sqrt v ^ 2) :=
      cauchy_schwarz_two _ _ _ _
    _ = (p + q) * (u + v) := by
      rw [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- The algebra in the proof of Proposition 2. -/
theorem entropy_algebra {n : ℕ} (hn : 1 ≤ n) {b α D S H T w : ℝ}
    (hb : EntropyConstantBound b) (hα : 0 ≤ α)
    (hH : 0 ≤ H) (hHS : H ≤ S) (hSD : S ≤ D) (hT : 0 ≤ T) (hTH : T ≤ ((n : ℝ) - 1) * H)
    (hw0 : 0 ≤ w) (hw : w ^ 2 ≤ (n : ℝ) / 2 * (D - H))
    (hov : α / 2 ≤ 1 - Real.exp (-S - T) + Real.exp (-S) * w) :
    α ^ 2 ≤ (2 * ((n : ℝ) + 1) + 4 * b * ((n : ℝ) - 1)) * D ∧
      α ≤ Real.sqrt (2 * (n : ℝ) * D) + 2 * (n : ℝ) * D := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_sub : 0 ≤ (n : ℝ) - 1 := by linarith
  have hb0 : 0 ≤ b := entropyConstantBound_nonneg hb
  have hS0 : 0 ≤ S := hH.trans hHS
  have hHD : H ≤ D := hHS.trans hSD
  have hDH : 0 ≤ D - H := sub_nonneg.mpr hHD
  constructor
  · let x := 1 - Real.exp (-S)
    let y := Real.exp (-S)
    let a₁ := 1 - Real.exp (-T)
    let v := a₁ + w
    have hy0 : 0 ≤ y := Real.exp_nonneg (-S)
    have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hx0 : 0 ≤ x := sub_nonneg.mpr hy1
    have ha₁0 : 0 ≤ a₁ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hv0 : 0 ≤ v := add_nonneg ha₁0 hw0
    have hy_sq1 : y ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hy0 hy1 2
    have hov' : α / 2 ≤ x + y * v := by
      have hexp : Real.exp (-S - T) = Real.exp (-S) * Real.exp (-T) := by
        rw [show -S - T = -S + -T by ring, Real.exp_add]
      have hrew : 1 - Real.exp (-S - T) + Real.exp (-S) * w = x + y * v := by
        dsimp [x, y, v, a₁]
        rw [hexp]
        ring
      linarith
    have hα_sq : (α / 2) ^ 2 ≤ (x + y * v) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hov' 2
    have hx_sq : x ^ 2 ≤ S / 2 * (1 - y ^ 2) := one_sub_exp_neg_sq_le hS0
    have hxyv_sq : (x + y * v) ^ 2 ≤ S / 2 + v ^ 2 := by
      have hcs := sq_add_le_of_sq_le
        (add_nonneg hx0 (mul_nonneg hy0 hv0))
        (by linarith : 0 ≤ S / 2) (sq_nonneg v)
        (sub_nonneg.mpr hy_sq1) (sq_nonneg y)
        hx_sq (by exact le_of_eq (by ring))
      calc
        (x + y * v) ^ 2 ≤ (S / 2 + v ^ 2) * (1 - y ^ 2 + y ^ 2) := hcs
        _ = S / 2 + v ^ 2 := by ring
    have ha₁_sq : a₁ ^ 2 ≤ b * ((n : ℝ) - 1) * H := by
      calc
        a₁ ^ 2 ≤ b * T := entropyConstantBound_apply_of_nonneg hb hT
        _ ≤ b * (((n : ℝ) - 1) * H) := mul_le_mul_of_nonneg_left hTH hb0
        _ = b * ((n : ℝ) - 1) * H := by ring
    have hv_sq : v ^ 2 ≤ (b * ((n : ℝ) - 1) + (n : ℝ) / 2) * D := by
      have hcs := sq_add_le_of_sq_le hv0
        (mul_nonneg hb0 hn_sub) (by linarith : 0 ≤ (n : ℝ) / 2)
        hH hDH ha₁_sq hw
      calc
        v ^ 2 ≤ (b * ((n : ℝ) - 1) + (n : ℝ) / 2) * (H + (D - H)) := hcs
        _ = (b * ((n : ℝ) - 1) + (n : ℝ) / 2) * D := by ring
    have hcomb : (α / 2) ^ 2 ≤ D / 2 + (b * ((n : ℝ) - 1) + (n : ℝ) / 2) * D := by
      linarith
    calc
      α ^ 2 = 4 * (α / 2) ^ 2 := by ring
      _ ≤ 4 * (D / 2 + (b * ((n : ℝ) - 1) + (n : ℝ) / 2) * D) := by linarith
      _ = (2 * ((n : ℝ) + 1) + 4 * b * ((n : ℝ) - 1)) * D := by ring
  · have hexp_st : 1 - Real.exp (-S - T) ≤ S + T := by
      linarith [Real.add_one_le_exp (-S - T)]
    have hexp_w : Real.exp (-S) * w ≤ w := by
      have hy1 : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_le_of_le_one_left hw0 hy1
    have hST : S + T ≤ (n : ℝ) * D := by
      have hTH' : ((n : ℝ) - 1) * H ≤ ((n : ℝ) - 1) * D :=
        mul_le_mul_of_nonneg_left hHD hn_sub
      calc
        S + T ≤ D + ((n : ℝ) - 1) * H := add_le_add hSD hTH
        _ ≤ D + ((n : ℝ) - 1) * D := add_le_add le_rfl hTH'
        _ = (n : ℝ) * D := by ring
    have hα_le : α ≤ 2 * w + 2 * (n : ℝ) * D := by
      linarith
    have h2w_sq : (2 * w) ^ 2 ≤ 2 * (n : ℝ) * D := by
      have hDH_le : D - H ≤ D := by linarith
      have hmul : 2 * (n : ℝ) * (D - H) ≤ 2 * (n : ℝ) * D :=
        mul_le_mul_of_nonneg_left hDH_le (by linarith)
      calc
        (2 * w) ^ 2 = 4 * w ^ 2 := by ring
        _ ≤ 4 * ((n : ℝ) / 2 * (D - H)) := by linarith
        _ = 2 * (n : ℝ) * (D - H) := by ring
        _ ≤ 2 * (n : ℝ) * D := hmul
    have h2w : 2 * w ≤ Real.sqrt (2 * (n : ℝ) * D) :=
      Real.le_sqrt_of_sq_le h2w_sq
    linarith

end CubeWulffV2
