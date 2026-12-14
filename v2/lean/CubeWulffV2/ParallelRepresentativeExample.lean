module

public import CubeWulffV2.BoxPerimeter
public import CubeWulffV2.ParallelCube
public import CubeWulffV2.PerimeterCalculus

@[expose] public section

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise

private theorem volume_univ_space_eq_top {n : ℕ} (hn : 0 < n) :
    volume (univ : Set (Space n)) = ⊤ := by
  by_contra! hfin
  let a := (volume (univ : Set (Space n))).toReal + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hbound := ENNReal.toReal_mono hfin
    (measure_mono (subset_univ (scaledCube n a 0)))
  rw [volume_scaledCube_real n (zero_le_one.trans ha)] at hbound
  have hpow : a ≤ a ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ ha hn
  have hcontr := hpow.trans hbound
  dsimp [a] at hcontr
  linarith

/-- A null modification of the unit cube can change every positive parallel set
from a finite-volume cube to all of space. -/
theorem cube_parallelSet_representative_example {n : ℕ} (hn : 0 < n) :
    ∃ D : Set (Space n), D.Countable ∧ Dense D ∧
      let F := cube n ∪ D
      F =ᵐ[volume] cube n ∧ volume F = 1 ∧
      HasFinitePerimeter (cube n) ∧ HasFinitePerimeter F ∧
      ∀ r : ℝ, 0 < r →
        cubeExpansion n F r = univ ∧ volume (cubeExpansion n F r) = ⊤ ∧
          volume (cubeExpansion n (cube n) r) = ENNReal.ofReal (1 + r) ^ n := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense (Space n)
  let F := cube n ∪ D
  have hAE : F =ᵐ[volume] cube n :=
    union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (hDcount.measure_zero volume))
  have hcube : cube n = centeredBox n (fun _ => 1) := by
    rw [cube_eq_pi, centeredBox_eq_pi]
  have hP : HasFinitePerimeter (cube n) :=
    hcube ▸ hasFinitePerimeter_centeredBox_of_pos n hn _ (fun _ => zero_lt_one)
  refine ⟨D, hDcount, hDdense, hAE, (measure_congr hAE).trans (volume_cube n), hP,
    (hasFinitePerimeter_congr_ae hAE).2 hP, ?_⟩
  intro r hr
  have hopen : IsOpen (scaledCube n r 0) :=
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hzero : (0 : Space n) ∈ scaledCube n r 0 := by
    intro i _
    change 0 - r / 2 < 0 ∧ 0 < 0 + r / 2
    constructor <;> linarith
  have hfull : cubeExpansion n F r = univ := by
    unfold cubeExpansion
    rw [← hopen.closure_add F, (hDdense.mono subset_union_right : Dense F).closure_eq]
    apply eq_univ_of_forall
    intro x
    exact ⟨x, mem_univ _, 0, hzero, add_zero _⟩
  refine ⟨hfull, hfull ▸ volume_univ_space_eq_top hn, ?_⟩
  have hscaled : cube n = scaledCube n 1 0 := by
    rw [cube_eq_pi, scaledCube]
    simp
  rw [cubeExpansion, hscaled, scaledCube_add_scaledCube n zero_lt_one hr, add_zero, volume_scaledCube]

end CubeWulffV2
