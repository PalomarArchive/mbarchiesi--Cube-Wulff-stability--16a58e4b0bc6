module

public import CubeWulffV2.TranslatedCubeDistance
import Mathlib.Topology.Order.IsLUB

@[expose] public section

/-! Zero Fraenkel asymmetry characterizes translates of the unit cube up to null sets. -/

namespace CubeWulffV2

open MeasureTheory Set Filter
open scoped symmDiff Topology

/-- For unit-volume sets, vanishing Fraenkel asymmetry is equivalent to equality almost
everywhere with a translate of the unit cube. -/
theorem alpha_eq_zero_iff {n : ℕ} {E : Set (Space n)} (hV : volume E = 1) :
    alpha n E = 0 ↔ ∃ z : Space n, E =ᵐ[volume] translatedCube n z := by
  constructor
  · intro hα
    let d (z : Space n) := (volume (E ∆ translatedCube n z)).toReal
    have hbelow : BddBelow (range d) := ⟨0, by
      rintro _ ⟨z, rfl⟩
      exact ENNReal.toReal_nonneg⟩
    obtain ⟨u, -, hu, hrange⟩ := exists_seq_tendsto_sInf (range_nonempty d) hbelow
    choose centers hcenters using hrange
    have hlim : Tendsto (fun k => d (centers k)) atTop (𝓝 0) := by
      change sInf (range d) = 0 at hα
      simpa only [hcenters, hα] using hu
    have hEfin : volume E ≠ ⊤ := by simp [hV]
    have hCfin (z : Space n) : volume (translatedCube n z) ≠ ⊤ := by simp [volume_translatedCube]
    have hpair (j k : ℕ) :
        (volume (translatedCube n (centers j) ∆ translatedCube n (centers k))).toReal ≤
          d (centers j) + d (centers k) := by
      simpa only [Measure.real, d, symmDiff_comm (translatedCube n (centers j)) E] using
        (measureReal_symmDiff_le (μ := volume) (s := translatedCube n (centers j)) (t := E)
          (translatedCube n (centers k)) (hCfin _) hEfin)
    have hcauchy : CauchySeq centers := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hη : 0 < min ε 1 / 2 := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hη)
      refine ⟨N, fun j hj k hk => ?_⟩
      have hsmall : d (centers j) + d (centers k) < min ε 1 := by
        linarith [hN j hj, hN k hk]
      have h := (hpair j k).trans_lt hsmall
      exact (dist_le_volume_symmDiff_translatedCube (h.trans_le (min_le_right _ _))).trans_lt
        (h.trans_le (min_le_left _ _))
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hcube : Tendsto
        (fun k => (volume (translatedCube n (centers k) ∆ translatedCube n z)).toReal)
        atTop (𝓝 0) := by
      have hcont : Continuous (fun w : Space n => 2 - 2 * ∏ i, max 0 (1 - |w i - z i|)) := by
        apply continuous_const.sub (continuous_const.mul _)
        apply continuous_finsetProd
        intro i _
        exact continuous_const.max (continuous_const.sub (((continuous_apply i).sub continuous_const).abs))
      have h := (hcont.tendsto z).comp hz
      simpa [Function.comp_def, volume_symmDiff_translatedCube] using h
    have hlimit : d z ≤ 0 := by
      have h := le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.add hcube)
        (Eventually.of_forall fun k =>
          measureReal_symmDiff_le (μ := volume) (s := E) (t := translatedCube n (centers k))
            (translatedCube n z) hEfin (hCfin _))
      simpa only [d, Measure.real, add_zero] using h
    have hfin : volume (E ∆ translatedCube n z) ≠ ⊤ :=
      measure_ne_top_of_subset symmDiff_subset_union (measure_union_ne_top hEfin (hCfin z))
    refine ⟨z, measure_symmDiff_eq_zero_iff.mp ?_⟩
    have hzero : d z = 0 := le_antisymm hlimit ENNReal.toReal_nonneg
    simpa [d, ENNReal.toReal_eq_zero_iff, hfin] using hzero
  · rintro ⟨z, hz⟩
    have h := alpha_le_candidate n E z
    rw [measure_symmDiff_eq_zero_iff.mpr hz, ENNReal.toReal_zero] at h
    exact le_antisymm h (alpha_nonneg n E)

end CubeWulffV2
