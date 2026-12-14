module

public import CubeWulffV2.UniformGridBoundary
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! A fixed positive mesh admits arbitrarily large uniform boxes whose
exterior mass is arbitrarily small. -/

namespace CubeWulffV2.RectangularGrid

open MeasureTheory Set

theorem exists_uniformInnerBox_small_tail {n : ℕ} (E : Set (Space n))
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (Rreq : ℝ) :
    ∃ m : ℕ, Rreq + 1 ≤ (m : ℝ) * h / 2 ∧
      (volume (E \ uniformInnerBox (m := m) (h := h)
        (fun _ => -((m : ℝ) * h / 2)))).toReal < δ := by
  let T := toMeasurable volume E
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTE : T =ᵐ[volume] E := hE.toMeasurable_ae_eq
  have hTfin : volume T ≠ ⊤ := by rwa [measure_congr hTE]
  obtain ⟨K, hKT, hKco, htail⟩ :=
    hT.exists_isCompact_sdiff_lt hTfin (show ENNReal.ofReal δ ≠ 0 by
      exact ENNReal.ofReal_ne_zero_iff.mpr hδ)
  obtain ⟨R, hKR⟩ := hKco.isBounded.subset_ball (0 : Space n)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * max (Rreq + 1) (R + h) / h)
  have hbig : max (Rreq + 1) (R + h) < (m : ℝ) * h / 2 := by
    have hh' : 2 * max (Rreq + 1) (R + h) < (m : ℝ) * h := by
      exact (div_lt_iff₀ hh).mp hm
    linarith
  have hreq : Rreq + 1 ≤ (m : ℝ) * h / 2 := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hbig)
  let origin : Space n := fun _ => -((m : ℝ) * h / 2)
  have hKbox : K ⊆ uniformInnerBox (m := m) (h := h) origin := by
    intro x hx i _
    have hball := hKR hx
    have hnorm : ‖x‖ < R := by simpa using hball
    have hcoord : |x i| < R := lt_of_le_of_lt (norm_le_pi_norm x i) hnorm
    have hbound : R + h < (m : ℝ) * h / 2 := lt_of_le_of_lt (le_max_right _ _) hbig
    change origin i + h ≤ x i ∧ x i ≤ origin i + h * ((m : ℝ) - 1)
    dsimp [origin]
    rw [abs_lt] at hcoord
    constructor <;> nlinarith
  have hsubset : T \ uniformInnerBox (m := m) (h := h) origin ⊆ T \ K := by
    rintro x ⟨hxT, hxout⟩
    exact ⟨hxT, fun hxK => hxout (hKbox hxK)⟩
  have hmeasure : volume (E \ uniformInnerBox (m := m) (h := h) origin) =
      volume (T \ uniformInnerBox (m := m) (h := h) origin) := by
    exact measure_congr (hTE.symm.diff (ae_eq_refl _))
  refine ⟨m, hreq, ?_⟩
  change (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal < δ
  rw [hmeasure]
  exact lt_of_le_of_lt (ENNReal.toReal_mono (htail.ne_top) (measure_mono hsubset))
    (ENNReal.toReal_lt_of_lt_ofReal htail)

end CubeWulffV2.RectangularGrid
