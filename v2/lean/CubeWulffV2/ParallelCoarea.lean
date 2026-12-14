module

public import CubeWulffV2.ParallelCube
public import CubeWulffV2.Target
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal

/-- Parallel-set coarea for the chosen representative of `E`.
The extended perimeter allows radii with infinite perimeter. -/
def CubeParallelCoarea (n : ℕ) (E : Set (Space n)) : Prop :=
  ∀ r : ℝ, 0 < r → volume (cubeExpansion n E r) ≠ ⊤ →
    volume E + (∫⁻ ρ in Ioo (0 : ℝ) r, perimeterENN (cubeExpansion n E ρ)) ≤
      volume (cubeExpansion n E r)

/-- The cube specialization of the parallel-set inequality in Barchiesi–Julin,
Lemma 3, for every Lebesgue measurable set of finite volume. -/
def CubeParallelCoareaLaw (n : ℕ) : Prop :=
  ∀ F : Set (Space n), NullMeasurableSet F volume → volume F ≠ ⊤ → CubeParallelCoarea n F

/-- Applying parallel-set coarea to the parallel set at the left endpoint gives
the perimeter integral over any interval of radii with finite terminal volume. -/
theorem parallelSet_coarea_increment {n : ℕ} {E : Set (Space n)} {u v : ℝ}
    (hco : CubeParallelCoareaLaw n) (hE : NullMeasurableSet E volume)
    (hu : 0 ≤ u) (huv : u < v) (hvfin : volume (parallelSet n E v) ≠ ⊤) :
    volume (parallelSet n E u) + (∫⁻ y in Ioo u v, perimeterENN (parallelSet n E y)) ≤
      volume (parallelSet n E v) := by
  have hum : NullMeasurableSet (parallelSet n E u) volume := by
    rcases hu.eq_or_lt with h | h
    · subst u
      simpa using hE
    · rw [parallelSet_of_pos n E h]
      exact (isOpen_cubeExpansion n E u).measurableSet.nullMeasurableSet
  have hufin := measure_ne_top_of_subset (parallelSet_mono n E hu huv.le) hvfin
  have hexpand := parallelSet_expand n E hu huv
  have hterminal : volume (cubeExpansion n (parallelSet n E u) (v - u)) ≠ ⊤ :=
    hexpand ▸ hvfin
  have hstep := hco _ hum hufin (v - u) (sub_pos.mpr huv) hterminal
  have htranslate : (fun s : ℝ => s + u) ⁻¹' Ioo u v = Ioo 0 (v - u) := by
    ext s
    change (u < s + u ∧ s + u < v) ↔ (0 < s ∧ s < v - u)
    have hleft : (u < s + u) ↔ 0 < s := by
      simpa only [zero_add] using (add_lt_add_iff_right u : 0 + u < s + u ↔ 0 < s)
    exact and_congr hleft lt_sub_iff_add_lt.symm
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) u).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight u).measurableEmbedding (fun y => perimeterENN (parallelSet n E y))
    (Ioo u v)
  rw [htranslate] at hshift
  have hper : (∫⁻ s in Ioo (0 : ℝ) (v - u),
      perimeterENN (cubeExpansion n (parallelSet n E u) s)) =
      ∫⁻ y in Ioo u v, perimeterENN (parallelSet n E y) := by
    rw [← hshift]
    apply lintegral_congr_ae
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
    change perimeterENN (cubeExpansion n (parallelSet n E u) s) =
      perimeterENN (parallelSet n E (s + u))
    rw [← parallelSet_expand n E hu (show u < s + u by linarith [hs.1]), add_sub_cancel_right]
  rwa [hexpand, hper] at hstep

/-- A constant lower bound for the parallel perimeters yields a lower bound
for the slope of the real parallel volume over the same interval. -/
theorem parallelSet_volume_slope {n : ℕ} {E : Set (Space n)} {u v b : ℝ}
    (hco : CubeParallelCoareaLaw n) (hE : NullMeasurableSet E volume)
    (hu : 0 ≤ u) (huv : u < v) (hvfin : volume (parallelSet n E v) ≠ ⊤)
    (hb : 0 ≤ b) (hbound : ∀ y ∈ Ioo u v,
      ENNReal.ofReal b ≤ perimeterENN (parallelSet n E y)) :
    b * (v - u) ≤ (volume (parallelSet n E v)).toReal -
      (volume (parallelSet n E u)).toReal := by
  have hinc := parallelSet_coarea_increment hco hE hu huv hvfin
  have hmono : (∫⁻ _ in Ioo u v, ENNReal.ofReal b) ≤
      ∫⁻ y in Ioo u v, perimeterENN (parallelSet n E y) :=
    lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hbound))
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hb] at hmono
  have htotal := ENNReal.toReal_mono hvfin ((add_le_add_right hmono _).trans hinc)
  have hufin := measure_ne_top_of_subset (parallelSet_mono n E hu huv.le) hvfin
  rw [ENNReal.toReal_add hufin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hb (sub_nonneg.mpr huv.le))] at htotal
  linarith only [htotal]

end CubeWulffV2
