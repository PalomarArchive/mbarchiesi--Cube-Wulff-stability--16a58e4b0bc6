module

public import CubeWulffV2.GridMeshSandwich
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-! Regularity and measure-error bounds for uniform finite-grid density. -/

namespace CubeWulffV2
namespace RectangularGrid

open MeasureTheory Set
open scoped symmDiff

theorem compact_open_approx {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤)
    {η : ENNReal} (hη : η ≠ 0) :
    ∃ K U : Set (Space n), IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
      volume (E ∆ U) < η ∧ volume (U \ K) < η := by
  obtain ⟨U, hU, hUfin, hUE⟩ := hE.exists_isOpen_symmDiff_lt hEfin hη
  obtain ⟨K, hKU, hK, hUK⟩ := hU.measurableSet.exists_isCompact_sdiff_lt
    hUfin.ne hη
  exact ⟨K, U, hK, hU, hKU, by simpa only [symmDiff_comm] using hUE, hUK⟩

theorem uniform_density_error_of_sandwich {n m : ℕ} {h : ℝ}
    (hh : 0 < h) (origin : Space n) (E K U : Set (Space n))
    (B : Finset (uniform n m h hh origin).Index)
    {ε : ℝ} (hε : 0 < ε)
    (hEU : volume (E ∆ U) < ENNReal.ofReal (ε / 2))
    (hUK : volume (U \ K) < ENNReal.ofReal (ε / 2))
    (hK : K ⊆ uniformHalfRealize hh origin B)
    (hU : uniformHalfRealize hh origin B ⊆ U) :
    (volume (E ∆ (uniform n m h hh origin).realize B)).toReal < ε := by
  let V := uniformHalfRealize hh origin B
  have hae : volume (E ∆ (uniform n m h hh origin).realize B) =
      volume (E ∆ V) := by
    exact measure_congr (Filter.EventuallyEqSet.symmDiff (s := E) (t := E)
      Filter.EventuallyEq.rfl (uniformHalfRealize_ae_realize hh origin B).symm)
  have hsub : U ∆ V ⊆ U \ K := by
    rw [symmDiff_comm, symmDiff_of_le hU]
    exact Set.sdiff_subset_sdiff_right hK
  have hle : volume (E ∆ V) ≤ volume (E ∆ U) + volume (U \ K) :=
    (measure_symmDiff_le E U V).trans
      (add_le_add_right (measure_mono hsub) _)
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by linarith : 0 ≤ ε / 2)
      (by linarith : 0 ≤ ε / 2)]
    congr 1
    ring
  have hlt : volume (E ∆ (uniform n m h hh origin).realize B) <
      ENNReal.ofReal ε := by
    rw [hae]
    exact lt_of_le_of_lt hle (by rw [← hsum]; exact ENNReal.add_lt_add hEU hUK)
  have hfin : volume (E ∆ (uniform n m h hh origin).realize B) ≠ ⊤ :=
    ne_top_of_lt hlt
  have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt
  simpa [ENNReal.toReal_ofReal hε.le] using this

/-- Uniform finite-grid density at every sufficiently fine mesh and every
sufficiently large centered grid. The large-grid condition can be strengthened
freely after choosing the mesh. -/
theorem uniform_grid_density {n : ℕ} {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ (h : ℝ) (hh : 0 < h), h < δ → ∀ m : ℕ,
        R + 1 ≤ (m : ℝ) * h / 2 →
        ∃ B : Finset (uniform n m h hh
          (fun _ => -((m : ℝ) * h / 2))).Index,
          (volume (E ∆ (uniform n m h hh
            (fun _ => -((m : ℝ) * h / 2))).realize B)).toReal < ε := by
  have hη : ENNReal.ofReal (ε / 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  obtain ⟨K, U, hK, hU, hKU, hEU, hUK⟩ := compact_open_approx hE hEfin hη
  obtain ⟨δ, R, hδ, hR, hmesh⟩ :=
    compact_open_uniform_mesh_sandwich K U hK hU hKU
  refine ⟨δ, R, hδ, hR, ?_⟩
  intro h hh hhδ m hm
  obtain ⟨B, hKB, hBU⟩ := hmesh h hh hhδ m hm
  exact ⟨B, uniform_density_error_of_sandwich hh
    (fun _ => -((m : ℝ) * h / 2)) E K U B hε hEU hUK hKB hBU⟩

end RectangularGrid
end CubeWulffV2
