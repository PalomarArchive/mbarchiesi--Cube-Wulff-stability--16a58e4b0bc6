module

public import CubeWulffV2.Asymmetry
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

/-! Translation invariance for actual sets and their Fraenkel asymmetry. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

def translateSet {n : ℕ} (E : Set (Space n)) (z : Space n) : Set (Space n) :=
  (fun x => x - z) ⁻¹' E

theorem volume_translateSet {n : ℕ} (E : Set (Space n)) (z : Space n) :
    volume (translateSet E z) = volume E := by
  simpa only [translateSet, sub_eq_add_neg] using measure_preimage_add_right volume (-z) E

theorem translateSet_symmDiff {n : ℕ} (E F : Set (Space n)) (z : Space n) :
    translateSet E z ∆ translateSet F z = translateSet (E ∆ F) z := rfl

theorem translateSet_cube {n : ℕ} (w z : Space n) :
    translateSet (translatedCube n w) z = translatedCube n (w + z) := by
  ext x
  simp only [translateSet, Set.mem_preimage, translatedCube, Set.mem_ofPred_eq]
  rw [sub_sub, add_comm z w]

theorem translated_candidate {n : ℕ} (E : Set (Space n)) (w z : Space n) :
    volume (translateSet E z ∆ translatedCube n (w + z)) =
      volume (E ∆ translatedCube n w) := by
  rw [← translateSet_cube, translateSet_symmDiff, volume_translateSet]

theorem alpha_translateSet {n : ℕ} (E : Set (Space n)) (z : Space n) :
    alpha n (translateSet E z) = alpha n E := by
  unfold alpha
  congr 1
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w - z, ?_⟩
    simpa only [sub_add_cancel] using congrArg ENNReal.toReal
      (translated_candidate E (w - z) z).symm
  · rintro ⟨w, rfl⟩
    exact ⟨w + z, congrArg ENNReal.toReal (translated_candidate E w z)⟩

end CubeWulffV2
