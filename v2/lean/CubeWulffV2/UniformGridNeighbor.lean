module

public import CubeWulffV2.GridAveraging

@[expose] public section

/-! Translation identities for adjacent cells of a uniform cubical grid. -/

namespace CubeWulffV2

open MeasureTheory Set

namespace RectangularGrid

variable {n m : ℕ} {h : ℝ} (hh : 0 < h) (origin : Space n)

private theorem uniform_lower_formula
    (a : (uniform n m h hh origin).Index) (j : Fin n) :
    (uniform n m h hh origin).lower a j = origin j + h * (a j).val := by
  simp only [lower, uniform, Fin.castSucc, Fin.castAdd, Fin.val_castLE]

private theorem uniform_upper_formula
    (a : (uniform n m h hh origin).Index) (j : Fin n) :
    (uniform n m h hh origin).upper a j = origin j + h * ((a j).val + 1) := by
  simp only [upper, uniform, Fin.val_succ, Nat.cast_add, Nat.cast_one]

theorem uniform_cellMass
    (a : (uniform n m h hh origin).Index) :
    (uniform n m h hh origin).cellMass a = h ^ n := by
  unfold cellMass
  simp_rw [uniform_width m h hh origin a]
  simp

/-- Consecutive cells in the common-mesh grid are exact translates by one
mesh step in the corresponding coordinate. -/
theorem uniform_cell_next_translate
    (a b : (uniform n m h hh origin).Index) (i : Fin n)
    (hab : (uniform n m h hh origin).Next a b i) :
    (uniform n m h hh origin).cell b =
      translateSet ((uniform n m h hh origin).cell a)
        (h • (Pi.single i (1 : ℝ) : Space n)) := by
  let U := uniform n m h hh origin
  let v : Space n := h • (Pi.single i (1 : ℝ) : Space n)
  have hv (j : Fin n) : v j = if j = i then h else 0 := by
    by_cases hj : j = i
    · subst j
      simp [v]
    · simp [v, hj]
  have hcuts (j : Fin n) :
      U.lower b j = U.lower a j + v j ∧
      U.upper b j = U.upper a j + v j := by
    by_cases hj : j = i
    · subst j
      have hindex : (b i).val = (a i).val + 1 := hab.1.symm
      rw [hv, ite_eq_left rfl,
        uniform_lower_formula hh origin b i, uniform_lower_formula hh origin a i,
        uniform_upper_formula hh origin b i, uniform_upper_formula hh origin a i]
      have hreal : ((b i).val : ℝ) = ((a i).val : ℝ) + 1 := by exact_mod_cast hindex
      constructor <;> nlinarith
    · have hindex : a j = b j := hab.2 j hj
      rw [hv, ite_eq_right hj,
        uniform_lower_formula hh origin b j, uniform_lower_formula hh origin a j,
        uniform_upper_formula hh origin b j, uniform_upper_formula hh origin a j,
        hindex]
      constructor <;> simp
  ext x
  change (∀ j, j ∈ (Set.univ : Set (Fin n)) → U.lower b j < x j ∧ x j < U.upper b j) ↔
    (∀ j, j ∈ (Set.univ : Set (Fin n)) → U.lower a j < (x - v) j ∧
      (x - v) j < U.upper a j)
  constructor
  · intro hx j hj
    obtain ⟨hl, hu⟩ := hx j hj
    obtain ⟨hlo, hup⟩ := hcuts j
    rw [Pi.sub_apply]
    constructor <;> linarith
  · intro hx j hj
    obtain ⟨hl, hu⟩ := hx j hj
    obtain ⟨hlo, hup⟩ := hcuts j
    rw [Pi.sub_apply] at hl hu
    constructor <;> linarith

/-- The occupancy of a cell is the occupancy of its neighbor after
translating the set by one mesh step. Both numerator and cell volume are
actual Lebesgue masses. -/
theorem uniform_occupiedFraction_next
    (E : Set (Space n))
    (a b : (uniform n m h hh origin).Index) (i : Fin n)
    (hab : (uniform n m h hh origin).Next a b i) :
    (uniform n m h hh origin).occupiedFraction E a =
      (uniform n m h hh origin).occupiedFraction
        (translateSet E (h • (Pi.single i (1 : ℝ) : Space n))) b := by
  let U := uniform n m h hh origin
  let v : Space n := h • (Pi.single i (1 : ℝ) : Space n)
  have hcell := uniform_cell_next_translate hh origin a b i hab
  have hset : translateSet (E ∩ U.cell a) v =
      translateSet E v ∩ U.cell b := by
    rw [hcell]
    rfl
  unfold occupiedFraction occupiedMass
  rw [uniform_cellMass hh origin a, uniform_cellMass hh origin b]
  rw [← hset, volume_translateSet]

/-- Concrete discrete variation estimate along a finite injectively paired
family of adjacent cells. The face weight is exactly the cell mass divided by
the mesh, hence summing over coordinate directions produces the usual exposed
face contribution after threshold coarea. -/
theorem uniform_adjacent_fraction_sum_le
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hEfin : volume E < ⊤) (i : Fin n)
    (hvar : directionalVariation E i < ⊤)
    (A : Finset (uniform n m h hh origin).Index)
    (next : (uniform n m h hh origin).Index →
      (uniform n m h hh origin).Index)
    (hnext : ∀ a ∈ A, (uniform n m h hh origin).Next a (next a) i)
    (hinj : Set.InjOn next (↑A : Set (uniform n m h hh origin).Index)) :
    (∑ a ∈ A,
      ((uniform n m h hh origin).cellMass a / h) *
        |(uniform n m h hh origin).occupiedFraction E a -
          (uniform n m h hh origin).occupiedFraction E (next a)|) ≤
      (directionalVariation E i).toReal := by
  let U := uniform n m h hh origin
  let v : Space n := h • (Pi.single i (1 : ℝ) : Space n)
  have hterms (a : U.Index) (ha : a ∈ A) :
      U.cellMass a *
        |U.occupiedFraction E a - U.occupiedFraction E (next a)| =
      U.cellMass (next a) *
        |U.occupiedFraction E (next a) -
          U.occupiedFraction (translateSet E v) (next a)| := by
    have hfrac := uniform_occupiedFraction_next hh origin E a (next a) i (hnext a ha)
    rw [uniform_cellMass hh origin a, uniform_cellMass hh origin (next a), hfrac,
      abs_sub_comm]
  have hsum : (∑ a ∈ A, U.cellMass a *
        |U.occupiedFraction E a - U.occupiedFraction E (next a)|) ≤
      h * (directionalVariation E i).toReal := by
    calc
      _ = ∑ a ∈ A, U.cellMass (next a) *
          |U.occupiedFraction E (next a) -
            U.occupiedFraction (translateSet E v) (next a)| := by
              apply Finset.sum_congr rfl
              intro a ha
              exact hterms a ha
      _ = ∑ b ∈ A.image next, U.cellMass b *
          |U.occupiedFraction E b - U.occupiedFraction (translateSet E v) b| := by
              rw [Finset.sum_image hinj]
      _ ≤ h * (directionalVariation E i).toReal :=
        U.sum_weighted_abs_occupiedFraction_translate_le hE hEfin i h hh.le hvar
          (A.image next)
  have hsum' : (∑ a ∈ A,
      ((U.cellMass a / h) *
        |U.occupiedFraction E a - U.occupiedFraction E (next a)|)) * h ≤
      h * (directionalVariation E i).toReal := by
    convert hsum using 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      field_simp
  exact le_of_mul_le_mul_right (by linarith) hh

noncomputable def uniformNextIndex (i : Fin n)
    (a : (uniform n m h hh origin).Index) :
    (uniform n m h hh origin).Index := by
  classical
  exact if ha : (a i).val + 1 < m then
    Function.update a i ⟨(a i).val + 1, ha⟩ else a

noncomputable def uniformEdgeStarts (i : Fin n) :
    Finset (uniform n m h hh origin).Index := by
  classical
  exact Finset.univ.filter (fun a => (a i).val + 1 < m)

theorem uniformNextIndex_next (i : Fin n)
    (a : (uniform n m h hh origin).Index)
    (ha : a ∈ uniformEdgeStarts (m := m) hh origin i) :
    (uniform n m h hh origin).Next a
      (uniformNextIndex hh origin i a) i := by
  have ha' : (a i).val + 1 < m := (Finset.mem_filter.mp ha).2
  unfold Next uniformNextIndex
  simp only [dite_eq_left ha']
  constructor
  · simp
  · intro j hj
    simp [Function.update_of_ne hj]

theorem uniformNextIndex_injOn (i : Fin n) :
    Set.InjOn (uniformNextIndex hh origin i)
      (↑(uniformEdgeStarts (m := m) hh origin i) : Set
        (uniform n m h hh origin).Index) := by
  intro a ha b hb heq
  have ha' : (a i).val + 1 < m := (Finset.mem_filter.mp ha).2
  have hb' : (b i).val + 1 < m := (Finset.mem_filter.mp hb).2
  funext j
  have hj := congrFun heq j
  by_cases hji : j = i
  · subst j
    simp [uniformNextIndex, ha', hb'] at hj
    exact Fin.ext (by omega)
  · simpa [uniformNextIndex, ha', hb', Function.update_of_ne hji] using hj

/-- The full interior-neighbor sum for a finite uniform grid, with no
combinatorial pairing hypothesis left to supply. Boundary faces are not
included and require a separate truncation estimate. -/
theorem uniform_all_adjacent_fraction_sum_le
    {E : Set (Space n)} (hE : NullMeasurableSet E volume)
    (hEfin : volume E < ⊤) (i : Fin n)
    (hvar : directionalVariation E i < ⊤) :
    (∑ a ∈ uniformEdgeStarts (m := m) hh origin i,
      (((uniform n m h hh origin).cellMass a / h) *
        |(uniform n m h hh origin).occupiedFraction E a -
          (uniform n m h hh origin).occupiedFraction E
            (uniformNextIndex hh origin i a)|)) ≤
      (directionalVariation E i).toReal := by
  exact uniform_adjacent_fraction_sum_le hh origin hE hEfin i hvar
    (uniformEdgeStarts (m := m) hh origin i) (uniformNextIndex hh origin i)
    (uniformNextIndex_next hh origin i) (uniformNextIndex_injOn hh origin i)

end RectangularGrid

end CubeWulffV2
