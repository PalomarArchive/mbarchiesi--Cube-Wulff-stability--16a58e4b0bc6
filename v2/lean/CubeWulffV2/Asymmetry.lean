module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
The unit cube and its Fraenkel asymmetry.  We use real-valued Lebesgue
measure for the symmetric-difference distance; the infimum is taken over all
translations of the cube.
-/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

abbrev Space (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) : Set (Space n) :=
  {x | ∀ i, -(1 / 2 : ℝ) < x i ∧ x i < 1 / 2}

def translatedCube (n : ℕ) (z : Space n) : Set (Space n) :=
  {x | x - z ∈ cube n}

noncomputable def alpha (n : ℕ) (E : Set (Space n)) : ℝ :=
  sInf (Set.range fun z : Space n => (volume (E ∆ translatedCube n z)).toReal)

/-- Symmetric-difference volume in terms of the two volumes and their overlap. -/
theorem symmDiff_real_formula {n : ℕ} {E F : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hF : NullMeasurableSet F volume)
    (hEfin : volume E ≠ ⊤) (hFfin : volume F ≠ ⊤) :
    (volume (E ∆ F)).toReal =
      (volume E).toReal + (volume F).toReal - 2 * (volume (E ∩ F)).toReal := by
  have h1 := measureReal_inter_add_sdiff₀ (μ := volume) (s := E) hF hEfin
  have h2 := measureReal_inter_add_sdiff₀ (μ := volume) (s := F) hE hFfin
  rw [Set.inter_comm F E] at h2
  rw [measure_symmDiff_eq hE hF, ENNReal.toReal_add
    (measure_ne_top_of_subset Set.sdiff_subset hEfin)
    (measure_ne_top_of_subset Set.sdiff_subset hFfin)]
  simp only [Measure.real] at h1 h2
  linarith

theorem cube_eq_pi (n : ℕ) :
    cube n = Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ioo]

theorem volume_cube (n : ℕ) : volume (cube n) = 1 := by
  rw [cube_eq_pi, volume_pi_pi]
  simp [Real.volume_Ioo]
  norm_num

theorem translatedCube_eq_pi (n : ℕ) (z : Space n) :
    translatedCube n z =
      Set.pi Set.univ (fun i : Fin n => Set.Ioo (z i - 1 / 2) (z i + 1 / 2)) := by
  ext x
  simp only [translatedCube, cube, Set.mem_ofPred_eq, Pi.sub_apply, Set.mem_pi,
    Set.mem_univ, true_implies, Set.mem_Ioo]
  constructor
  · intro hx i
    have hi := hx i
    constructor <;> linarith [hi.1, hi.2]
  · intro hx i
    have hi := hx i
    constructor <;> linarith [hi.1, hi.2]

theorem volume_translatedCube (n : ℕ) (z : Space n) :
    volume (translatedCube n z) = 1 := by
  rw [translatedCube_eq_pi, volume_pi_pi]
  simp [Real.volume_Ioo]
  norm_num

private theorem alpha_candidates_bddBelow (n : ℕ) (E : Set (Space n)) :
    BddBelow (Set.range fun z : Space n => (volume (E ∆ translatedCube n z)).toReal) := by
  refine ⟨0, ?_⟩
  rintro y ⟨z, rfl⟩
  exact ENNReal.toReal_nonneg

theorem alpha_nonneg (n : ℕ) (E : Set (Space n)) : 0 ≤ alpha n E := by
  unfold alpha
  apply le_csInf (Set.range_nonempty _)
  rintro y ⟨z, rfl⟩
  exact ENNReal.toReal_nonneg

theorem alpha_le_candidate (n : ℕ) (E : Set (Space n)) (z : Space n) :
    alpha n E ≤ (volume (E ∆ translatedCube n z)).toReal := by
  unfold alpha
  exact csInf_le (alpha_candidates_bddBelow n E) ⟨z, rfl⟩

theorem alpha_le_two (n : ℕ) {E : Set (Space n)} (hE : volume E = 1) :
    alpha n E ≤ 2 := by
  let C := translatedCube n (0 : Space n)
  have hC : volume C = 1 := volume_translatedCube n 0
  have hEC : volume (E ∪ C) ≠ ⊤ := by
    exact measure_union_ne_top (by rw [hE]; norm_num) (by rw [hC]; norm_num)
  have hdist : (volume (E ∆ C)).toReal ≤ 2 := by
    calc
      (volume (E ∆ C)).toReal ≤ (volume (E ∪ C)).toReal :=
        measureReal_mono symmDiff_subset_union hEC
      _ ≤ (volume E).toReal + (volume C).toReal := measureReal_union_le E C
      _ = 2 := by
        simp [hE, hC]
        norm_num
  exact (alpha_le_candidate n E 0).trans hdist

theorem alpha_lipschitz (n : ℕ) {E F : Set (Space n)}
    (hE : volume E = 1) (hF : volume F = 1) :
    |alpha n E - alpha n F| ≤ (volume (E ∆ F)).toReal := by
  let d := (volume (E ∆ F)).toReal
  have hEfin : volume E ≠ ⊤ := by rw [hE]; norm_num
  have hFfin : volume F ≠ ⊤ := by rw [hF]; norm_num
  have hEF : alpha n E ≤ alpha n F + d := by
    have h : alpha n E - d ≤ alpha n F := by
      change alpha n E - d ≤
        sInf (Set.range fun z : Space n => (volume (F ∆ translatedCube n z)).toReal)
      apply le_csInf (Set.range_nonempty _)
      rintro y ⟨z, rfl⟩
      have htri := (measureReal_symmDiff_le (μ := volume) (s := E) (t := F)
        (translatedCube n z) hEfin hFfin)
      have hinf := alpha_le_candidate n E z
      simp only [Measure.real] at htri
      dsimp [d] at *
      linarith
    linarith
  have hFE : alpha n F ≤ alpha n E + d := by
    have h : alpha n F - d ≤ alpha n E := by
      change alpha n F - d ≤
        sInf (Set.range fun z : Space n => (volume (E ∆ translatedCube n z)).toReal)
      apply le_csInf (Set.range_nonempty _)
      rintro y ⟨z, rfl⟩
      have htri := (measureReal_symmDiff_le (μ := volume) (s := F) (t := E)
        (translatedCube n z) hFfin hEfin)
      have hinf := alpha_le_candidate n F z
      have hcomm : F ∆ E = E ∆ F := symmDiff_comm F E
      rw [hcomm] at htri
      simp only [Measure.real] at htri
      dsimp [d] at *
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

end CubeWulffV2
