module

public import CubeWulffV2.Asymmetry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact threshold coarea for finitely many scalar cell values.  The analytic
grid-recovery construction can use these identities once its averaging and
translation bounds have been established. -/

namespace CubeWulffV2

open MeasureTheory Set

noncomputable def levelBit (a t : ℝ) : ℝ := if t < a then 1 else 0

theorem levelBit_eq_indicator (a : ℝ) :
    levelBit a = (Set.Iio a).indicator (fun _ => (1 : ℝ)) := rfl

theorem integral_levelBit {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    (∫ t in Set.Ioo (0 : ℝ) 1, levelBit a t) = a := by
  rw [levelBit_eq_indicator, setIntegral_indicator measurableSet_Iio]
  have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio a = Set.Ioo 0 a := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro ⟨⟨ht, _⟩, hta⟩
      exact ⟨ht, hta⟩
    · rintro ⟨ht, hta⟩
      exact ⟨⟨ht, hta.trans_le ha₁⟩, hta⟩
  rw [hset, setIntegral_const]
  simp [Measure.real, Real.volume_Ioo, ha]

theorem integrableOn_levelBit (a : ℝ) :
    IntegrableOn (levelBit a) (Set.Ioo (0 : ℝ) 1) := by
  rw [levelBit_eq_indicator]
  have hh : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    exact integrableOn_const (by simp [Real.volume_Ioo])
  exact hh.indicator measurableSet_Iio

theorem levelBit_mono {a b : ℝ} (hab : a ≤ b) (t : ℝ) : levelBit a t ≤ levelBit b t := by
  unfold levelBit
  by_cases ha : t < a
  · simp [ha, ha.trans_le hab]
  · simp only [ite_eq_right_iff.mpr (fun h => (ha h).elim)]
    split_ifs <;> norm_num

theorem integrableOn_levelBit_difference (a b : ℝ) :
    IntegrableOn (fun t => |levelBit a t - levelBit b t|) (Set.Ioo (0 : ℝ) 1) := by
  change Integrable (fun t => |levelBit a t - levelBit b t|) (volume.restrict (Set.Ioo 0 1))
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    ((integrableOn_levelBit a).sub (integrableOn_levelBit b)).norm

/-- The scalar layer-cake identity underlying both error and perimeter coarea. -/
theorem integral_levelBit_difference {a b : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    (∫ t in Set.Ioo (0 : ℝ) 1, |levelBit a t - levelBit b t|) = |a - b| := by
  have one_way {a b : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
      (hab : a ≤ b) :
      (∫ t in Set.Ioo (0 : ℝ) 1, |levelBit a t - levelBit b t|) = b - a := by
    have hh : (fun t => |levelBit a t - levelBit b t|) =
        (fun t => levelBit b t - levelBit a t) := by
      funext t
      rw [abs_of_nonpos (sub_nonpos.mpr (levelBit_mono hab t))]
      ring
    rw [hh, integral_sub (integrableOn_levelBit b) (integrableOn_levelBit a),
      integral_levelBit hb hb₁, integral_levelBit ha ha₁]
  rcases le_total a b with hab | hba
  · rw [one_way ha ha₁ hb hb₁ hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · simp_rw [abs_sub_comm (levelBit a _) (levelBit b _)]
    rw [one_way hb hb₁ ha ha₁ hba, abs_of_nonneg (sub_nonneg.mpr hba)]

/-- Select one threshold controlling perimeter and approximation error together.
The hypotheses here are averaged estimates, not pointwise recovery assumptions. -/
theorem exists_threshold_cost_le (P e : ℝ → ℝ) {L A B : ℝ} (hL : 0 ≤ L)
    (hP : IntegrableOn P (Set.Ioo (0 : ℝ) 1))
    (he : IntegrableOn e (Set.Ioo (0 : ℝ) 1))
    (hPA : (∫ t in Set.Ioo (0 : ℝ) 1, P t) ≤ A)
    (heB : (∫ t in Set.Ioo (0 : ℝ) 1, e t) ≤ B) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, P t + L * e t ≤ A + L * B := by
  have hcost := hP.add (he.const_mul L)
  obtain ⟨t, ht, hc⟩ := exists_le_setAverage
    (by simp [Real.volume_Ioo] : volume (Set.Ioo (0 : ℝ) 1) ≠ 0)
    (by simp [Real.volume_Ioo] : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤) hcost
  simp only [setAverage_eq, Measure.real, Real.volume_Ioo] at hc
  norm_num at hc
  rw [integral_add hP (he.const_mul L), integral_const_mul] at hc
  exact ⟨t, ht, hc.trans (add_le_add hPA (mul_le_mul_of_nonneg_left heB hL))⟩

theorem exists_threshold_recovery_bounds (P e : ℝ → ℝ) {L A B : ℝ} (hL : 0 < L)
    (hP : IntegrableOn P (Set.Ioo (0 : ℝ) 1))
    (he : IntegrableOn e (Set.Ioo (0 : ℝ) 1))
    (hP₀ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ P t)
    (he₀ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ e t)
    (hPA : (∫ t in Set.Ioo (0 : ℝ) 1, P t) ≤ A)
    (heB : (∫ t in Set.Ioo (0 : ℝ) 1, e t) ≤ B) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, P t ≤ A + L * B ∧ e t ≤ (A + L * B) / L := by
  obtain ⟨t, ht, hc⟩ := exists_threshold_cost_le P e hL.le hP he hPA heB
  refine ⟨t, ht, ?_, ?_⟩
  · have hh := mul_nonneg hL.le (he₀ t ht)
    linarith
  · apply (le_div_iff₀ hL).mpr
    nlinarith [hP₀ t ht]

end CubeWulffV2
