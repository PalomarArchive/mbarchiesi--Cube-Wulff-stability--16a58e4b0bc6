module

public import CubeWulffV2.ParallelRadius
public import CubeWulffV2.UnionRadius
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! Transfer of asymmetry to a normalized parallel set when its volume radius has small excess. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal

/-- The initial asymmetry written in radius units, denoted by δ in equation (44). -/
noncomputable def asymmetryRadiusDeficit (n : ℕ) (E : Set (Space n)) : ℝ :=
  (1 + alpha n E / 2) ^ ((1 : ℝ) / n) - 1

theorem asymmetryRadiusDeficit_nonneg (n : ℕ) (E : Set (Space n)) :
    0 ≤ asymmetryRadiusDeficit n E := by
  unfold asymmetryRadiusDeficit
  apply sub_nonneg.mpr
  calc
    1 = (1 : ℝ) ^ ((1 : ℝ) / n) := (Real.one_rpow _).symm
    _ ≤ (1 + alpha n E / 2) ^ ((1 : ℝ) / n) :=
      Real.rpow_le_rpow zero_le_one (by linarith [alpha_nonneg n E]) (by positivity)

theorem alpha_div_le_asymmetryRadiusDeficit {n : ℕ} (hn : 0 < n) {E : Set (Space n)}
    (hV : volume E = 1) :
    alpha n E / (4 * n) ≤ asymmetryRadiusDeficit n E / (1 + asymmetryRadiusDeficit n E) := by
  let b := alpha n E
  let d := asymmetryRadiusDeficit n E
  have hb : 0 ≤ b := alpha_nonneg n E
  have hb₂ : b ≤ 2 := alpha_le_two n hV
  have hd : 0 ≤ d := asymmetryRadiusDeficit_nonneg n E
  have hd₁ : 0 < 1 + d := by positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow : (1 + d) ^ n = 1 + b / 2 := by
    rw [show 1 + d = (1 + b / 2) ^ ((1 : ℝ) / n) by
      dsimp [d, b, asymmetryRadiusDeficit]
      ring, one_div, Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  have hBernoulli := one_add_mul_sub_le_pow
    (show (-1 : ℝ) ≤ (1 + d)⁻¹ by linarith [inv_nonneg.mpr hd₁.le]) n
  rw [inv_pow, hpow] at hBernoulli
  have hinv : (1 + d)⁻¹ - 1 = -(d / (1 + d)) := by
    field_simp
    ring
  rw [hinv] at hBernoulli
  have hdiff : 1 - (1 + b / 2)⁻¹ = b / (2 + b) := by
    field_simp
    ring
  have hfrac : b / 4 ≤ b / (2 + b) := by
    exact div_le_div_of_nonneg_left hb (by positivity) (by linarith)
  change b / (4 * (n : ℝ)) ≤ d / (1 + d)
  rw [← div_div, div_le_iff₀ hn', mul_comm]
  linarith

theorem parallelRadiusExcess_lowerBound_of_large_coefficient {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} (hV : volume E = 1) {r κ : ℝ} (hr : 0 < r)
    (hκ : κ ≤ 1 / (n : ℝ))
    (hlarge : asymmetryRadiusDeficit n E / 2 ≤ parallelRadiusExcess n E r) :
    (κ / 16 * alpha n E ^ 2) * (r / (1 + r)) ≤ parallelRadiusExcess n E r := by
  let b := alpha n E
  let d := asymmetryRadiusDeficit n E
  have hb : 0 ≤ b := alpha_nonneg n E
  have hb₂ : b ≤ 2 := alpha_le_two n hV
  have hd : 0 ≤ d := asymmetryRadiusDeficit_nonneg n E
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : d / (1 + d) ≤ d := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hr' : r / (1 + r) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hcoeff : κ / 16 * b ^ 2 ≤ b / (8 * (n : ℝ)) := by
    calc
      _ ≤ (1 / (n : ℝ)) / 16 * b ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκ (by norm_num)) (sq_nonneg b)
      _ = b ^ 2 / (16 * (n : ℝ)) := by ring
      _ ≤ (2 * b) / (16 * (n : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg hb (sub_nonneg.mpr hb₂)]
      _ = b / (8 * (n : ℝ)) := by ring
  change (κ / 16 * b ^ 2) * (r / (1 + r)) ≤ _
  calc
    _ ≤ b / (8 * (n : ℝ)) * (r / (1 + r)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ ≤ b / (8 * (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hr' (by positivity)
    _ = (b / (4 * (n : ℝ))) / 2 := by ring
    _ ≤ d / 2 :=
      div_le_div_of_nonneg_right ((alpha_div_le_asymmetryRadiusDeficit hn hV).trans hd') (by norm_num)
    _ ≤ _ := hlarge

theorem parallel_asymmetry_lowerBound {n : ℕ} (hn : 0 < n) {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hV : volume E = 1) {u r : ℝ} (hu : 0 < u)
    (hur : u ≤ r) (hfin : volume (parallelSet n E r) ≠ ⊤)
    (hsmall : parallelRadiusExcess n E r < asymmetryRadiusDeficit n E / 2) :
    alpha n E / (4 * (1 + u)) ≤
      alpha n (dilateSet (parallelVolumeRadius n E u)⁻¹ (parallelSet n E u)) := by
  let a := parallelVolumeRadius n E u
  let d := asymmetryRadiusDeficit n E
  let b := alpha n (dilateSet a⁻¹ (parallelSet n E u))
  have hd : 0 ≤ d := asymmetryRadiusDeficit_nonneg n E
  have hd₁ : 0 < 1 + d := by positivity
  have hb : 0 ≤ b := alpha_nonneg n _
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ a := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hufin := measure_ne_top_of_subset (parallelSet_mono n E hu.le hur) hfin
  have hmono := monotoneOn_parallelRadiusExcess hn hE hV hfin
  have hsmall_u : a - 1 - u ≤ d / 2 :=
    ((hmono ⟨hu.le, hur⟩ ⟨hu.le.trans hur, le_rfl⟩ hur).trans_lt hsmall).le
  have ha_bound : a ≤ (1 + u) * (1 + d) := by
    nlinarith [mul_nonneg hu.le hd]
  have hunion : 1 + u + d ≤ a * (1 + b / 2) ^ ((1 : ℝ) / n) := by
    have h := union_radius hn hE hV hu ((parallelSet_of_pos n E hu) ▸ hufin)
    change u + (1 + alpha n E / 2) ^ ((1 : ℝ) / n) ≤ _ at h
    simp only [← parallelSet_of_pos n E hu] at h
    change u + (1 + alpha n E / 2) ^ ((1 : ℝ) / n) ≤
      a * (1 + b / 2) ^ ((1 : ℝ) / n) at h
    dsimp [d, asymmetryRadiusDeficit]
    linarith
  have hroot : (1 + b / 2) ^ ((1 : ℝ) / n) ≤ 1 + b / (2 * (n : ℝ)) := by
    have h := rpow_one_add_le_one_add_mul_self (show (-1 : ℝ) ≤ b / 2 by linarith)
      (show 0 ≤ (1 : ℝ) / n by positivity) ((div_le_iff₀ hn').mpr (by simpa using hn₁))
    convert h using 1
    ring
  have hab : (n : ℝ) * d ≤ a * b := by
    have h := hunion.trans (mul_le_mul_of_nonneg_left hroot ha)
    have h' : d / 2 ≤ a * (b / (2 * (n : ℝ))) := by linarith
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h'
    linarith
  have hα := alpha_div_le_asymmetryRadiusDeficit hn hV
  change alpha n E / (4 * (n : ℝ)) ≤ d / (1 + d) at hα
  rw [div_le_div_iff₀ (by positivity) hd₁] at hα
  change alpha n E / (4 * (1 + u)) ≤ b
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd₁
  calc
    _ ≤ d * (4 * (n : ℝ)) := hα
    _ = 4 * ((n : ℝ) * d) := by ring
    _ ≤ 4 * (a * b) := mul_le_mul_of_nonneg_left hab (by norm_num)
    _ ≤ 4 * ((1 + u) * (1 + d) * b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_bound hb) (by norm_num)
    _ = b * (4 * (1 + u)) * (1 + d) := by ring

end CubeWulffV2
