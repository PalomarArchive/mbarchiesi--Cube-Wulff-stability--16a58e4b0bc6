module

public import CubeWulffV2.ParallelCube
public import CubeWulffV2.CubeBrunnMinkowski
public import Mathlib.Analysis.Calculus.Monotone

@[expose] public section

namespace CubeWulffV2
open MeasureTheory Set
open scoped ENNReal

/-- The real volume radius of a parallel set, used on intervals of finite expansion volume. -/
noncomputable def parallelVolumeRadius (n : ℕ) (E : Set (Space n)) (r : ℝ) : ℝ :=
  (volume (parallelSet n E r)).toReal ^ ((1 : ℝ) / n)

/-- The excess of the volume radius over that of an expanded unit cube. -/
noncomputable def parallelRadiusExcess (n : ℕ) (E : Set (Space n)) (r : ℝ) : ℝ :=
  parallelVolumeRadius n E r - 1 - r

theorem parallelVolumeRadius_pow {n : ℕ} (hn : 0 < n) (E : Set (Space n)) (u : ℝ) :
    parallelVolumeRadius n E u ^ n = (volume (parallelSet n E u)).toReal := by
  rw [parallelVolumeRadius, one_div, Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn.ne']

theorem monotoneOn_parallelVolumeRadius {n : ℕ} {E : Set (Space n)} {r : ℝ}
    (hfin : volume (parallelSet n E r) ≠ ⊤) : MonotoneOn (parallelVolumeRadius n E) (Icc 0 r) := by
  intro u hu v hv huv
  have hvfin := ne_top_of_le_ne_top hfin (measure_mono (parallelSet_mono n E hv.1 hv.2))
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (measureReal_mono (parallelSet_mono n E hu.1 huv) hvfin) (by positivity)

theorem ae_differentiableAt_parallelVolumeRadius {n : ℕ} {E : Set (Space n)} {r : ℝ}
    (hfin : volume (parallelSet n E r) ≠ ⊤) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 r), DifferentiableAt ℝ (parallelVolumeRadius n E) u := by
  have hm := (monotoneOn_parallelVolumeRadius hfin).mono (Ioo_subset_Icc_self : Ioo 0 r ⊆ Icc 0 r)
  filter_upwards [hm.ae_differentiableWithinAt measurableSet_Ioo, ae_restrict_mem measurableSet_Ioo]
    with u hd hu
  exact hd.differentiableAt (isOpen_Ioo.mem_nhds hu)

@[simp] theorem parallelRadiusExcess_zero {n : ℕ} {E : Set (Space n)} (hu : volume E = 1) :
    parallelRadiusExcess n E 0 = 0 := by
  simp [parallelRadiusExcess, parallelVolumeRadius, hu]

theorem parallelVolumeRadius_growth {n : ℕ} (hn : 0 < n) {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hpos : volume E ≠ 0) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hvfin : volume (parallelSet n E v) ≠ ⊤) :
    parallelVolumeRadius n E u + (v - u) ≤ parallelVolumeRadius n E v := by
  have hum : NullMeasurableSet (parallelSet n E u) volume := by
    rcases hu.eq_or_lt with h | h
    · subst u; simpa using hE
    · rw [parallelSet_of_pos n E h]
      exact (isOpen_cubeExpansion n E u).measurableSet.nullMeasurableSet
  have hufin := ne_top_of_le_ne_top hvfin (measure_mono (parallelSet_mono n E hu huv.le))
  have hsub := parallelSet_mono n E (le_refl 0) hu
  rw [parallelSet_zero] at hsub
  have huvol := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono hsub)).ne'
  have heq := parallelSet_expand n E hu huv
  have hexp : volume (cubeExpansion n (parallelSet n E u) (v - u)) ≠ ⊤ := heq ▸ hvfin
  have hg := volume_add_scaledCube_real_rpow_lowerBound hn hum hufin huvol (sub_pos.mpr huv) hexp
  change _ ≤ (volume (cubeExpansion n (parallelSet n E u) (v - u))).toReal ^ _ at hg
  rwa [heq] at hg

/-- Monotonicity includes the value at zero for the originally chosen representative. -/
theorem monotoneOn_parallelRadiusExcess {n : ℕ} (hn : 0 < n) {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hu : volume E = 1) {r : ℝ}
    (hfin : volume (parallelSet n E r) ≠ ⊤) :
    MonotoneOn (parallelRadiusExcess n E) (Icc 0 r) := by
  intro u hus v hvs huv
  rcases huv.eq_or_lt with rfl | huv
  · rfl
  have hvfin := ne_top_of_le_ne_top hfin (measure_mono (parallelSet_mono n E hvs.1 hvs.2))
  have hg := parallelVolumeRadius_growth hn hE (by rw [hu]; exact one_ne_zero) hus.1 huv hvfin
  unfold parallelRadiusExcess
  linarith

end CubeWulffV2
