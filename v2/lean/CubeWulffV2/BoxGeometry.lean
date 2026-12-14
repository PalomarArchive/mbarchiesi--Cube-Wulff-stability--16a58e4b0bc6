module

public import CubeWulffV2.Asymmetry
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Axis-parallel boxes, their volume, and overlap with a translated unit cube. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

def centeredBox (n : ℕ) (ℓ : Fin n → ℝ) : Set (Space n) :=
  {x | ∀ i, -(ℓ i / 2) < x i ∧ x i < ℓ i / 2}

theorem centeredBox_eq_pi (n : ℕ) (ℓ : Fin n → ℝ) :
    centeredBox n ℓ =
      Set.pi Set.univ (fun i : Fin n => Set.Ioo (-(ℓ i / 2)) (ℓ i / 2)) := by
  ext x
  simp only [centeredBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    true_implies, Set.mem_Ioo]

theorem volume_centeredBox (n : ℕ) (ℓ : Fin n → ℝ) :
    volume (centeredBox n ℓ) = ∏ i, ENNReal.ofReal (ℓ i) := by
  rw [centeredBox_eq_pi, Real.volume_pi_Ioo]
  congr 1
  funext i
  ring_nf

theorem volume_centeredBox_toReal (n : ℕ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) :
    (volume (centeredBox n ℓ)).toReal = ∏ i, ℓ i := by
  rw [volume_centeredBox, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (hℓ _)]

theorem overlap_le_prod_min (n : ℕ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (z : Space n) :
    (volume (centeredBox n ℓ ∩ translatedCube n z)).toReal ≤
      ∏ i, min (ℓ i) 1 := by
  rw [centeredBox_eq_pi, translatedCube_eq_pi,
    ← Set.pi_inter_distrib, volume_pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    exact ENNReal.toReal_nonneg
  · intro i _
    apply le_min
    · have hfin : volume (Set.Ioo (-(ℓ i / 2)) (ℓ i / 2)) ≠ ⊤ := by
        simp [Real.volume_Ioo]
      calc
        (volume (Set.Ioo (-(ℓ i / 2)) (ℓ i / 2) ∩
          Set.Ioo (z i - 1 / 2) (z i + 1 / 2))).toReal ≤
            (volume (Set.Ioo (-(ℓ i / 2)) (ℓ i / 2))).toReal :=
          measureReal_mono Set.inter_subset_left hfin
        _ = ℓ i := by
          have hlen : ℓ i / 2 - -(ℓ i / 2) = ℓ i := by ring
          simp [Real.volume_Ioo, hlen, (hℓ i).le]
    · have hfin : volume (Set.Ioo (z i - 1 / 2) (z i + 1 / 2)) ≠ ⊤ := by
        simp [Real.volume_Ioo]
      calc
        (volume (Set.Ioo (-(ℓ i / 2)) (ℓ i / 2) ∩
          Set.Ioo (z i - 1 / 2) (z i + 1 / 2))).toReal ≤
            (volume (Set.Ioo (z i - 1 / 2) (z i + 1 / 2))).toReal :=
          measureReal_mono Set.inter_subset_right hfin
        _ = 1 := by
          rw [Real.volume_Ioo]
          norm_num

private theorem centered_interval_inter_unit (a : ℝ) :
    Set.Ioo (-(a / 2)) (a / 2) ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) =
      Set.Ioo (-((min a 1) / 2)) ((min a 1) / 2) := by
  by_cases h : a ≤ 1
  · have hm : min a 1 = a := min_eq_left h
    rw [hm]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo]
    constructor
    · intro hx
      exact hx.1
    · intro hx
      exact ⟨hx, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · have h' : 1 < a := lt_of_not_ge h
    have hm : min a 1 = 1 := min_eq_right h'.le
    rw [hm]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo]
    constructor
    · intro hx
      exact hx.2
    · intro hx
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hx⟩

theorem overlap_center_eq_prod_min (n : ℕ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    (volume (centeredBox n ℓ ∩ translatedCube n 0)).toReal =
      ∏ i, min (ℓ i) 1 := by
  rw [centeredBox_eq_pi, translatedCube_eq_pi,
    ← Set.pi_inter_distrib, volume_pi_pi, ENNReal.toReal_prod]
  simp only [Pi.zero_apply, zero_sub, zero_add]
  congr 1
  funext i
  rw [centered_interval_inter_unit (ℓ i)]
  have hmin : 0 ≤ min (ℓ i) 1 := le_of_lt (lt_min (hℓ i) zero_lt_one)
  have hlen : min (ℓ i) 1 / 2 - -(min (ℓ i) 1 / 2) = min (ℓ i) 1 := by ring
  rw [Real.volume_Ioo, hlen, ENNReal.toReal_ofReal hmin]

theorem overlap_le_center (n : ℕ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (z : Space n) :
    (volume (centeredBox n ℓ ∩ translatedCube n z)).toReal ≤
      (volume (centeredBox n ℓ ∩ translatedCube n 0)).toReal := by
  rw [overlap_center_eq_prod_min n ℓ hℓ]
  exact overlap_le_prod_min n ℓ hℓ z

theorem measurableSet_centeredBox (n : ℕ) (ℓ : Fin n → ℝ) :
    MeasurableSet (centeredBox n ℓ) := by
  rw [centeredBox_eq_pi]
  exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)

theorem measurableSet_translatedCube (n : ℕ) (z : Space n) :
    MeasurableSet (translatedCube n z) := by
  rw [translatedCube_eq_pi]
  exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)

private theorem symmDiff_measure_of_unit_volume (n : ℕ)
    {E : Set (Space n)} (hE : MeasurableSet E) (hvol : volume E = 1)
    (z : Space n) :
    (volume (E ∆ translatedCube n z)).toReal =
      2 - 2 * (volume (E ∩ translatedCube n z)).toReal := by
  have hEfin : volume E ≠ ⊤ := by rw [hvol]; norm_num
  have hCfin : volume (translatedCube n z) ≠ ⊤ := by
    rw [volume_translatedCube]; norm_num
  rw [symmDiff_real_formula hE.nullMeasurableSet
    (measurableSet_translatedCube n z).nullMeasurableSet hEfin hCfin,
    hvol, volume_translatedCube]
  norm_num

/-- The Fraenkel asymmetry of a unit-volume centered axis-parallel box is
attained by the centered cube. -/
theorem alpha_centeredBox (n : ℕ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (hvol : volume (centeredBox n ℓ) = 1) :
    alpha n (centeredBox n ℓ) = 2 * (1 - ∏ i, min (ℓ i) 1) := by
  let E := centeredBox n ℓ
  have hE : MeasurableSet E := measurableSet_centeredBox n ℓ
  have hC := overlap_center_eq_prod_min n ℓ hℓ
  have hlower : 2 * (1 - ∏ i, min (ℓ i) 1) ≤ alpha n E := by
    unfold alpha
    apply le_csInf (Set.range_nonempty _)
    rintro y ⟨z, rfl⟩
    have hsymm := symmDiff_measure_of_unit_volume n hE hvol z
    have hover := overlap_le_prod_min n ℓ hℓ z
    dsimp [E] at hsymm hover
    linarith
  have hupper : alpha n E ≤ 2 * (1 - ∏ i, min (ℓ i) 1) := by
    have h := alpha_le_candidate n E 0
    have hsymm := symmDiff_measure_of_unit_volume n hE hvol 0
    rw [hC] at hsymm
    dsimp [E] at h hsymm
    linarith
  exact le_antisymm hupper hlower

end CubeWulffV2
