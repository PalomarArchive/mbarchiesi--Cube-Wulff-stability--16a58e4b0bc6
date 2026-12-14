module

public import CubeWulffV2.ParallelRadius
public import CubeWulffV2.PerimeterSemicontinuity

@[expose] public section

namespace CubeWulffV2
open Filter MeasureTheory Set
open scoped ENNReal symmDiff Topology

/-- At a positive radius where the volume radius is continuous, the perimeters
of larger parallel sets eventually dominate every strictly smaller bound. -/
theorem eventually_le_parallelPerimeterENN_of_continuousAt {n : ℕ} (hn : 0 < n)
    {E : Set (Space n)} {x r : ℝ} (hx : 0 < x) (hxr : x < r)
    (hfin : volume (parallelSet n E r) ≠ ⊤)
    (hcont : ContinuousAt (parallelVolumeRadius n E) x) {b : ℝ}
    (hb : ENNReal.ofReal b < perimeterENN (parallelSet n E x)) :
    ∀ᶠ y in 𝓝[>] x, ENNReal.ofReal b ≤ perimeterENN (parallelSet n E y) := by
  by_contra h
  have hbad : ∃ᶠ y in 𝓝[>] x, perimeterENN (parallelSet n E y) < ENNReal.ofReal b := by
    simpa only [Filter.Frequently, not_lt] using h
  have hbelow : ∀ᶠ y in 𝓝[>] x, y < r :=
    (eventually_lt_nhds hxr).filter_mono nhdsWithin_le_nhds
  have habove : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  obtain ⟨y, hy, hybad⟩ := exists_seq_forall_of_frequently (hbad.and_eventually (habove.and hbelow))
  have hmeas {u : ℝ} (hu : 0 < u) : MeasurableSet (parallelSet n E u) := by
    rw [parallelSet_of_pos n E hu]
    exact (isOpen_cubeExpansion n E u).measurableSet
  have hsubset k : parallelSet n E x ⊆ parallelSet n E (y k) :=
    parallelSet_mono n E hx.le (hybad k).2.1.le
  have hyfin k : volume (parallelSet n E (y k)) ≠ ⊤ :=
    measure_ne_top_of_subset (parallelSet_mono n E (hx.trans (hybad k).2.1).le
      (hybad k).2.2.le) hfin
  have hdiff k :
      (volume (parallelSet n E (y k) ∆ parallelSet n E x)).toReal =
        (volume (parallelSet n E (y k))).toReal - (volume (parallelSet n E x)).toReal := by
    rw [symmDiff_of_ge (hsubset k)]
    exact measureReal_sdiff (hsubset k) (hmeas hx) (hyfin k)
  have hvol : Tendsto (fun k => (volume (parallelSet n E (y k))).toReal) atTop
      (𝓝 (volume (parallelSet n E x)).toReal) := by
    simpa only [Function.comp_apply, parallelVolumeRadius_pow hn] using
      (hcont.tendsto.comp (hy.mono_right nhdsWithin_le_nhds)).pow n
  have hconv : Tendsto (fun k => (volume (parallelSet n E (y k) ∆ parallelSet n E x)).toReal)
      atTop (𝓝 0) := by
    simpa only [hdiff, sub_self] using
      hvol.sub (tendsto_const_nhds (x := (volume (parallelSet n E x)).toReal))
  have hlsc := perimeterENN_le_liminf (hmeas hx).nullMeasurableSet
    (fun k => (hmeas (hx.trans (hybad k).2.1)).nullMeasurableSet)
    (fun k => by
      rw [symmDiff_of_ge (hsubset k)]
      exact measure_ne_top_of_subset sdiff_subset (hyfin k))
    hconv
  have hlim := liminf_le_liminf (f := atTop)
    (Eventually.of_forall fun k => (hybad k).1.le)
  rw [liminf_const] at hlim
  exact hb.not_ge (hlsc.trans hlim)

end CubeWulffV2
