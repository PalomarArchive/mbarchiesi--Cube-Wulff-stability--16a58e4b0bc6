module

public import CubeWulffV2.UniformFaceBound
public import CubeWulffV2.UniformGridBoundary
public import CubeWulffV2.PerimeterCalculus

@[expose] public section

/-! The exterior face cost of a finite uniform grid is controlled by mass
outside its inner box. -/

namespace CubeWulffV2.RectangularGrid

open MeasureTheory Set

variable {n m : ℕ} {h : ℝ} (hh : 0 < h) (origin : Space n)

private theorem not_edge_mem_boundary (i : Fin n)
    (a : (uniform n m h hh origin).Index)
    (ha : a ∉ uniformEdgeStarts (m := m) hh origin i) :
    a ∈ uniformBoundaryIndices (m := m) hh origin := by
  have hlast : (a i).val + 1 = m := by
    have hn : ¬(a i).val + 1 < m := by
      simpa [uniformEdgeStarts] using ha
    have hlt : (a i).val < m := by simp [uniform]
    omega
  simp only [uniformBoundaryIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, Or.inr hlast⟩

private theorem not_left_mem_boundary (i : Fin n)
    (a : (uniform n m h hh origin).Index)
    (ha : a ∉ uniformLeftStarts (m := m) hh origin i) :
    a ∈ uniformBoundaryIndices (m := m) hh origin := by
  have hzero : (a i).val = 0 := by
    have hn : ¬0 < (a i).val := by
      simpa [uniformLeftStarts] using ha
    omega
  simp only [uniformBoundaryIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, Or.inl hzero⟩

theorem uniform_boundary_fraction_sum_le (E : Set (Space n)) (i : Fin n) :
    uniformBoundaryFractionSum (m := m) hh origin E i ≤
      2 * (∑ a ∈ uniformBoundaryIndices (m := m) hh origin,
        (uniform n m h hh origin).occupiedFraction E a) := by
  let U := uniform n m h hh origin
  let B := uniformBoundaryIndices (m := m) hh origin
  have hright :
      (∑ a ∈ Finset.univ.filter (fun a : U.Index =>
        a ∉ uniformEdgeStarts (m := m) hh origin i), U.occupiedFraction E a) ≤
      ∑ a ∈ B, U.occupiedFraction E a := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact not_edge_mem_boundary hh origin i a (Finset.mem_filter.mp ha).2
    · intro a _ _
      exact U.occupiedFraction_nonneg E a
  have hleft :
      (∑ a ∈ Finset.univ.filter (fun a : U.Index =>
        a ∉ uniformLeftStarts (m := m) hh origin i), U.occupiedFraction E a) ≤
      ∑ a ∈ B, U.occupiedFraction E a := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact not_left_mem_boundary hh origin i a (Finset.mem_filter.mp ha).2
    · intro a _ _
      exact U.occupiedFraction_nonneg E a
  unfold uniformBoundaryFractionSum
  change _ + _ ≤ 2 * (∑ a ∈ B, U.occupiedFraction E a)
  linarith

theorem uniform_faceArea_mul_fraction_eq_mass_div
    (E : Set (Space n)) (a : (uniform n m h hh origin).Index)
    (i : Fin n) :
    (uniform n m h hh origin).faceArea a i *
      (uniform n m h hh origin).occupiedFraction E a =
    (uniform n m h hh origin).occupiedMass E a / h := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro hz
    subst n
    exact Fin.elim0 i)
  have hp : h ^ n = h ^ (n - 1) * h := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [uniform_faceArea hh origin a i, occupiedFraction,
    uniform_cellMass hh origin a, hp]
  field_simp

theorem uniform_boundary_face_cost_le_tail
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hEfin : volume E ≠ ⊤) (i : Fin n) :
    h ^ (n - 1) * uniformBoundaryFractionSum (m := m) hh origin E i ≤
      (2 / h) *
        (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal := by
  have hpow : 0 ≤ h ^ (n - 1) := pow_nonneg hh.le _
  have hbound := uniform_boundary_fraction_sum_le (m := m) hh origin E i
  have hsum := uniform_boundary_occupiedMass_le (m := m) hh origin hE hEfin
  have hfrac : h ^ (n - 1) *
      (∑ a ∈ uniformBoundaryIndices (m := m) hh origin,
        (uniform n m h hh origin).occupiedFraction E a) =
      (∑ a ∈ uniformBoundaryIndices (m := m) hh origin,
        (uniform n m h hh origin).occupiedMass E a) / h := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simpa only [uniform_faceArea hh origin a i] using
      uniform_faceArea_mul_fraction_eq_mass_div hh origin E a i
  calc
    h ^ (n - 1) * uniformBoundaryFractionSum (m := m) hh origin E i ≤
        h ^ (n - 1) * (2 * ∑ a ∈ uniformBoundaryIndices (m := m) hh origin,
          (uniform n m h hh origin).occupiedFraction E a) :=
            mul_le_mul_of_nonneg_left hbound hpow
    _ = (2 / h) * (∑ a ∈ uniformBoundaryIndices (m := m) hh origin,
          (uniform n m h hh origin).occupiedMass E a) := by
            calc
              _ = 2 * (h ^ (n - 1) * ∑ a ∈ uniformBoundaryIndices (m := m) hh origin,
                  (uniform n m h hh origin).occupiedFraction E a) := by ring
              _ = _ := by rw [hfrac]; ring
    _ ≤ (2 / h) *
          (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) hh.le)

theorem uniform_interior_face_cost_le_variation
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hEfin : volume E < ⊤) (i : Fin n)
    (hvar : directionalVariation E i < ⊤) :
    h ^ (n - 1) *
      (∑ a ∈ uniformEdgeStarts (m := m) hh origin i,
        |(uniform n m h hh origin).occupiedFraction E a -
          (uniform n m h hh origin).occupiedFraction E
            (uniformNextIndex hh origin i a)|) ≤
      (directionalVariation E i).toReal := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro hz
    subst n
    exact Fin.elim0 i)
  have hp : h ^ n = h ^ (n - 1) * h := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hc : h ^ n / h = h ^ (n - 1) := by
    rw [hp]
    field_simp
  have hmain := uniform_all_adjacent_fraction_sum_le (m := m) hh origin hE hEfin i hvar
  simp_rw [uniform_cellMass hh origin, hc] at hmain
  rwa [Finset.mul_sum] 

/-- The expected face perimeter of finite-grid thresholding is bounded by
the actual distributional perimeter plus the exterior truncation mass. -/
theorem uniform_integral_facePerimeter_le_perimeter_add_tail
    {E : Set (Space n)} (hE : HasFinitePerimeter E)
    (hEfin : volume E < ⊤) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
      (uniform n m h hh origin).facePerimeter
        ((uniform n m h hh origin).thresholdOccupancy E t)) ≤
      perimeter E + (n : ℝ) / h *
        (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal := by
  let U := uniform n m h hh origin
  let tail : ℝ := (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal
  have hdir (i : Fin n) :
      h ^ (n - 1) *
        (∑ a : U.Index,
          (U.orientedFractionCost E a (U.rightNeighbor a i) +
            U.orientedFractionCost E a (U.leftNeighbor a i))) ≤
      (directionalVariation E i).toReal + (2 / h) * tail := by
    rw [uniform_orientedCost_sum_eq_interior_add_boundary hh origin E i]
    have hi := uniform_interior_face_cost_le_variation (m := m) hh origin hE.1 hEfin i
      (hE.directionalVariation_lt_top i)
    have hb := uniform_boundary_face_cost_le_tail (m := m) hh origin hE.1 hEfin.ne i
    dsimp [tail]
    nlinarith
  rw [U.integral_facePerimeter_threshold E]
  dsimp only [U]
  simp_rw [uniform_faceArea hh origin]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsum :
      h ^ (n - 1) *
        (∑ i : Fin n, ∑ a : U.Index,
          (U.orientedFractionCost E a (U.rightNeighbor a i) +
            U.orientedFractionCost E a (U.leftNeighbor a i))) ≤
      (∑ i : Fin n, (directionalVariation E i).toReal) +
        (n : ℝ) * ((2 / h) * tail) := by
    rw [Finset.mul_sum]
    calc
      (∑ i : Fin n, h ^ (n - 1) * ∑ a : U.Index,
          (U.orientedFractionCost E a (U.rightNeighbor a i) +
            U.orientedFractionCost E a (U.leftNeighbor a i))) ≤
          ∑ i : Fin n, ((directionalVariation E i).toReal + (2 / h) * tail) :=
            Finset.sum_le_sum (fun i _ => hdir i)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hper : perimeter E = (∑ i : Fin n, (directionalVariation E i).toReal) / 2 := by
    unfold perimeter perimeterENN
    rw [ENNReal.toReal_div, ENNReal.toReal_sum]
    · norm_num
    · intro i _
      exact (hE.directionalVariation_lt_top i).ne
  rw [hper]
  dsimp [tail] at hsum ⊢
  have hsum' :
      h ^ (n - 1) *
        (∑ i : Fin n, ∑ a : (uniform n m h hh origin).Index,
          ((uniform n m h hh origin).orientedFractionCost E a
              ((uniform n m h hh origin).rightNeighbor a i) +
            (uniform n m h hh origin).orientedFractionCost E a
              ((uniform n m h hh origin).leftNeighbor a i))) ≤
      (∑ i : Fin n, (directionalVariation E i).toReal) +
        (n : ℝ) * ((2 / h) *
          (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal) := by
    simpa only [U] using hsum
  calc
    _ ≤ ((∑ i : Fin n, (directionalVariation E i).toReal) +
        (n : ℝ) * ((2 / h) *
          (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal)) / 2 :=
            div_le_div_of_nonneg_right hsum' (by norm_num)
    _ = _ := by ring

end CubeWulffV2.RectangularGrid
