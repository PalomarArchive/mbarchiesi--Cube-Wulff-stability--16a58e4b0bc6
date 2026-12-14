module

public import CubeWulffV2.Target
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Bounded compact continuous approximation in L¹. Clipping the ordinary
compact approximation to [-1,1] preserves support and decreases its error. -/

namespace CubeWulffV2

open MeasureTheory Function

def clipUnit (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem clipUnit_bound (t : ℝ) : |clipUnit t| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clipUnit_zero : clipUnit 0 = 0 := by norm_num [clipUnit]

theorem continuous_clipUnit : Continuous clipUnit :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_sub_clipUnit_le {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) :
    |a - clipUnit b| ≤ |a - b| := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  by_cases hb₁ : b ≤ -1
  · have hb₂ : b ≤ 1 := by linarith
    rw [clipUnit, min_eq_right hb₂, max_eq_left hb₁]
    rw [abs_of_nonneg (by linarith : 0 ≤ a - -1),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    linarith
  · by_cases hb₂ : 1 ≤ b
    · rw [clipUnit, min_eq_left hb₂, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [abs_of_nonpos (by linarith : a - 1 ≤ 0),
        abs_of_nonpos (by linarith : a - b ≤ 0)]
      linarith
    · rw [clipUnit, min_eq_right (le_of_not_ge hb₂),
        max_eq_right (le_of_not_ge hb₁)]

/-- Compact continuous L¹ approximation with the same uniform unit bound. -/
theorem exists_bounded_compact_L1_approx {n : ℕ} {f : Space n → ℝ}
    (hf : Integrable f volume) (hfb : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Space n → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∀ x, |g x| ≤ 1) ∧ Integrable g volume ∧
      (∫ x, |f x - g x|) ≤ ε := by
  obtain ⟨g, hgc, herr, hg, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le hε
  let k : Space n → ℝ := clipUnit ∘ g
  have hk : Continuous k := continuous_clipUnit.comp hg
  have hkc : HasCompactSupport k := hgc.comp_left clipUnit_zero
  have hki : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  refine ⟨k, hk, hkc, fun x => clipUnit_bound (g x), hki, ?_⟩
  calc
    (∫ x, |f x - k x|) ≤ ∫ x, |f x - g x| :=
      integral_mono (hf.sub hki).abs (hf.sub hgi).abs
        (fun x => abs_sub_clipUnit_le (hfb x) (g x))
    _ ≤ ε := by simpa only [Real.norm_eq_abs] using herr

end CubeWulffV2
