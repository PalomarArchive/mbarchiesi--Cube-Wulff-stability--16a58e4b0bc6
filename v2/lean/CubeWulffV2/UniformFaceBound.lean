module

public import CubeWulffV2.GridFaceCoarea
public import CubeWulffV2.UniformGridNeighbor

@[expose] public section

/-! Uniform-grid face coarea and its interior/boundary decomposition. -/

namespace CubeWulffV2

open MeasureTheory Set

namespace RectangularGrid

variable {n m : ℕ} {h : ℝ} (hh : 0 < h) (origin : Space n)

theorem uniform_faceArea
    (a : (uniform n m h hh origin).Index) (i : Fin n) :
    (uniform n m h hh origin).faceArea a i = h ^ (n - 1) := by
  unfold faceArea
  simp_rw [uniform_width m h hh origin a]
  simp

theorem uniform_rightNeighbor_of_edge
    (a : (uniform n m h hh origin).Index) (i : Fin n)
    (ha : a ∈ uniformEdgeStarts (m := m) hh origin i) :
    (uniform n m h hh origin).rightNeighbor a i =
      some (uniformNextIndex hh origin i a) :=
  ((uniform n m h hh origin).rightNeighbor_eq_some_iff a _ i).mpr
    (uniformNextIndex_next hh origin i a ha)

theorem uniform_rightNeighbor_of_no_edge
    (a : (uniform n m h hh origin).Index) (i : Fin n)
    (ha : a ∉ uniformEdgeStarts (m := m) hh origin i) :
    (uniform n m h hh origin).rightNeighbor a i = none := by
  have hnot : ¬∃ b, (uniform n m h hh origin).Next a b i := by
    rintro ⟨b, hab⟩
    have hno : ¬(a i).val + 1 < m := by
      simpa [uniformEdgeStarts] using ha
    have hb : (b i).val < m := by simp [uniform]
    have hn := hab.1
    omega
  unfold rightNeighbor
  simp [hnot]

noncomputable def uniformPrevIndex (i : Fin n)
    (a : (uniform n m h hh origin).Index) :
    (uniform n m h hh origin).Index := by
  classical
  exact if ha : 0 < (a i).val then
    Function.update a i ⟨(a i).val - 1, by
      omega⟩ else a

noncomputable def uniformLeftStarts (i : Fin n) :
    Finset (uniform n m h hh origin).Index := by
  classical
  exact Finset.univ.filter (fun a => 0 < (a i).val)

theorem uniformPrevIndex_next (i : Fin n)
    (a : (uniform n m h hh origin).Index)
    (ha : a ∈ uniformLeftStarts (m := m) hh origin i) :
    (uniform n m h hh origin).Next
      (uniformPrevIndex hh origin i a) a i := by
  have ha' : 0 < (a i).val := (Finset.mem_filter.mp ha).2
  unfold Next uniformPrevIndex
  simp only [dite_eq_left ha']
  constructor
  · simp only [Function.update_self]
    omega
  · intro j hj
    simp [Function.update_of_ne hj]

theorem uniform_leftNeighbor_of_left
    (a : (uniform n m h hh origin).Index) (i : Fin n)
    (ha : a ∈ uniformLeftStarts (m := m) hh origin i) :
    (uniform n m h hh origin).leftNeighbor a i =
      some (uniformPrevIndex hh origin i a) :=
  ((uniform n m h hh origin).leftNeighbor_eq_some_iff a _ i).mpr
    (uniformPrevIndex_next hh origin i a ha)

theorem uniform_leftNeighbor_of_no_left
    (a : (uniform n m h hh origin).Index) (i : Fin n)
    (ha : a ∉ uniformLeftStarts (m := m) hh origin i) :
    (uniform n m h hh origin).leftNeighbor a i = none := by
  have hnot : ¬∃ b, (uniform n m h hh origin).Next b a i := by
    rintro ⟨b, hab⟩
    have hno : ¬0 < (a i).val := by
      simpa [uniformLeftStarts] using ha
    have hn := hab.1
    omega
  unfold leftNeighbor
  simp [hnot]

theorem uniform_next_mem_leftStarts (i : Fin n)
    (a : (uniform n m h hh origin).Index)
    (ha : a ∈ uniformEdgeStarts (m := m) hh origin i) :
    uniformNextIndex hh origin i a ∈
      uniformLeftStarts (m := m) hh origin i := by
  have hn := uniformNextIndex_next hh origin i a ha
  have hpos : 0 < ((uniformNextIndex hh origin i a) i).val := by
    have hv := hn.1
    omega
  simp [uniformLeftStarts, hpos]

theorem uniform_prev_mem_edgeStarts (i : Fin n)
    (b : (uniform n m h hh origin).Index)
    (hb : b ∈ uniformLeftStarts (m := m) hh origin i) :
    uniformPrevIndex hh origin i b ∈
      uniformEdgeStarts (m := m) hh origin i := by
  have hn := uniformPrevIndex_next hh origin i b hb
  have hlt : ((uniformPrevIndex hh origin i b) i).val + 1 < m := by
    have hv := hn.1
    have hb' : (b i).val < m := by simp [uniform]
    omega
  simp [uniformEdgeStarts, hlt]

theorem uniform_prev_next_eq (i : Fin n)
    (a : (uniform n m h hh origin).Index)
    (ha : a ∈ uniformEdgeStarts (m := m) hh origin i) :
    uniformPrevIndex hh origin i (uniformNextIndex hh origin i a) = a := by
  let b := uniformNextIndex hh origin i a
  have hb := uniform_next_mem_leftStarts hh origin i a ha
  have h₁ := uniformNextIndex_next hh origin i a ha
  have h₂ := uniformPrevIndex_next hh origin i b hb
  exact ((uniform n m h hh origin).next_left_unique h₁ h₂).symm

theorem uniform_next_prev_eq (i : Fin n)
    (b : (uniform n m h hh origin).Index)
    (hb : b ∈ uniformLeftStarts (m := m) hh origin i) :
    uniformNextIndex hh origin i (uniformPrevIndex hh origin i b) = b := by
  let a := uniformPrevIndex hh origin i b
  have ha := uniform_prev_mem_edgeStarts hh origin i b hb
  have h₁ := uniformPrevIndex_next hh origin i b hb
  have h₂ := uniformNextIndex_next hh origin i a ha
  exact ((uniform n m h hh origin).next_right_unique h₁ h₂).symm

theorem uniform_image_edgeStarts_eq_leftStarts (i : Fin n) :
    (uniformEdgeStarts (m := m) hh origin i).image
      (uniformNextIndex hh origin i) =
    uniformLeftStarts (m := m) hh origin i := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact uniform_next_mem_leftStarts hh origin i a ha
  · intro hb
    apply Finset.mem_image.mpr
    exact ⟨uniformPrevIndex hh origin i b,
      uniform_prev_mem_edgeStarts hh origin i b hb,
      uniform_next_prev_eq hh origin i b hb⟩

theorem uniform_orientedCost_right (E : Set (Space n))
    (a : (uniform n m h hh origin).Index) (i : Fin n) :
    (uniform n m h hh origin).orientedFractionCost E a
      ((uniform n m h hh origin).rightNeighbor a i) =
    if a ∈ uniformEdgeStarts (m := m) hh origin i then
      max ((uniform n m h hh origin).occupiedFraction E a -
        (uniform n m h hh origin).occupiedFraction E
          (uniformNextIndex hh origin i a)) 0
    else (uniform n m h hh origin).occupiedFraction E a := by
  by_cases ha : a ∈ uniformEdgeStarts (m := m) hh origin i
  · rw [uniform_rightNeighbor_of_edge hh origin a i ha]
    simp [orientedFractionCost, ha]
  · rw [uniform_rightNeighbor_of_no_edge hh origin a i ha]
    simp [orientedFractionCost, ha]

theorem uniform_orientedCost_left (E : Set (Space n))
    (a : (uniform n m h hh origin).Index) (i : Fin n) :
    (uniform n m h hh origin).orientedFractionCost E a
      ((uniform n m h hh origin).leftNeighbor a i) =
    if a ∈ uniformLeftStarts (m := m) hh origin i then
      max ((uniform n m h hh origin).occupiedFraction E a -
        (uniform n m h hh origin).occupiedFraction E
          (uniformPrevIndex hh origin i a)) 0
    else (uniform n m h hh origin).occupiedFraction E a := by
  by_cases ha : a ∈ uniformLeftStarts (m := m) hh origin i
  · rw [uniform_leftNeighbor_of_left hh origin a i ha]
    simp [orientedFractionCost, ha]
  · rw [uniform_leftNeighbor_of_no_left hh origin a i ha]
    simp [orientedFractionCost, ha]

theorem uniform_sum_rightCost (E : Set (Space n)) (i : Fin n) :
    (∑ a : (uniform n m h hh origin).Index,
      (uniform n m h hh origin).orientedFractionCost E a
        ((uniform n m h hh origin).rightNeighbor a i)) =
    (∑ a ∈ uniformEdgeStarts (m := m) hh origin i,
      max ((uniform n m h hh origin).occupiedFraction E a -
        (uniform n m h hh origin).occupiedFraction E
          (uniformNextIndex hh origin i a)) 0) +
    (∑ a ∈ Finset.univ.filter
      (fun a : (uniform n m h hh origin).Index =>
        a ∉ uniformEdgeStarts (m := m) hh origin i),
      (uniform n m h hh origin).occupiedFraction E a) := by
  classical
  simp_rw [uniform_orientedCost_right hh origin E]
  simp [Finset.sum_ite, uniformEdgeStarts]

theorem uniform_sum_leftCost (E : Set (Space n)) (i : Fin n) :
    (∑ a : (uniform n m h hh origin).Index,
      (uniform n m h hh origin).orientedFractionCost E a
        ((uniform n m h hh origin).leftNeighbor a i)) =
    (∑ a ∈ uniformLeftStarts (m := m) hh origin i,
      max ((uniform n m h hh origin).occupiedFraction E a -
        (uniform n m h hh origin).occupiedFraction E
          (uniformPrevIndex hh origin i a)) 0) +
    (∑ a ∈ Finset.univ.filter
      (fun a : (uniform n m h hh origin).Index =>
        a ∉ uniformLeftStarts (m := m) hh origin i),
      (uniform n m h hh origin).occupiedFraction E a) := by
  classical
  simp_rw [uniform_orientedCost_left hh origin E]
  simp [Finset.sum_ite, uniformLeftStarts]

theorem uniform_sum_leftInterior_eq_reverse (E : Set (Space n)) (i : Fin n) :
    (∑ b ∈ uniformLeftStarts (m := m) hh origin i,
      max ((uniform n m h hh origin).occupiedFraction E b -
        (uniform n m h hh origin).occupiedFraction E
          (uniformPrevIndex hh origin i b)) 0) =
    (∑ a ∈ uniformEdgeStarts (m := m) hh origin i,
      max ((uniform n m h hh origin).occupiedFraction E
          (uniformNextIndex hh origin i a) -
        (uniform n m h hh origin).occupiedFraction E a) 0) := by
  classical
  rw [← uniform_image_edgeStarts_eq_leftStarts hh origin i]
  rw [Finset.sum_image (uniformNextIndex_injOn hh origin i)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [uniform_prev_next_eq hh origin i a ha]

noncomputable def uniformBoundaryFractionSum (E : Set (Space n)) (i : Fin n) : ℝ :=
  (∑ a ∈ Finset.univ.filter
      (fun a : (uniform n m h hh origin).Index =>
        a ∉ uniformEdgeStarts (m := m) hh origin i),
      (uniform n m h hh origin).occupiedFraction E a) +
  (∑ a ∈ Finset.univ.filter
      (fun a : (uniform n m h hh origin).Index =>
        a ∉ uniformLeftStarts (m := m) hh origin i),
      (uniform n m h hh origin).occupiedFraction E a)

private theorem max_sub_add_reverse_eq_abs (a b : ℝ) :
    max (a - b) 0 + max (b - a) 0 = |a - b| := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right (sub_nonpos.mpr hab),
      max_eq_left (sub_nonneg.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hba),
      max_eq_right (sub_nonpos.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- Interior oriented face costs pair to one absolute difference; the other
two sums are precisely the exterior boundary contributions. -/
theorem uniform_orientedCost_sum_eq_interior_add_boundary
    (E : Set (Space n)) (i : Fin n) :
    (∑ a : (uniform n m h hh origin).Index,
      ((uniform n m h hh origin).orientedFractionCost E a
          ((uniform n m h hh origin).rightNeighbor a i) +
        (uniform n m h hh origin).orientedFractionCost E a
          ((uniform n m h hh origin).leftNeighbor a i))) =
      (∑ a ∈ uniformEdgeStarts (m := m) hh origin i,
        |(uniform n m h hh origin).occupiedFraction E a -
          (uniform n m h hh origin).occupiedFraction E
            (uniformNextIndex hh origin i a)|) +
        uniformBoundaryFractionSum (m := m) hh origin E i := by
  rw [Finset.sum_add_distrib,
    uniform_sum_rightCost hh origin E i,
    uniform_sum_leftCost hh origin E i,
    uniform_sum_leftInterior_eq_reverse hh origin E i]
  unfold uniformBoundaryFractionSum
  let U := uniform n m h hh origin
  let S := uniformEdgeStarts (m := m) hh origin i
  let s₁ : ℝ := ∑ a ∈ S, max (U.occupiedFraction E a -
    U.occupiedFraction E (uniformNextIndex hh origin i a)) 0
  let s₂ : ℝ := ∑ a ∈ S, max (U.occupiedFraction E
    (uniformNextIndex hh origin i a) - U.occupiedFraction E a) 0
  let s : ℝ := ∑ a ∈ S,
    |U.occupiedFraction E a - U.occupiedFraction E (uniformNextIndex hh origin i a)|
  let b₁ : ℝ := ∑ a ∈ Finset.univ.filter
    (fun a : U.Index => a ∉ S), U.occupiedFraction E a
  let b₂ : ℝ := ∑ a ∈ Finset.univ.filter
    (fun a : U.Index => a ∉ uniformLeftStarts (m := m) hh origin i),
      U.occupiedFraction E a
  change (s₁ + b₁) + (s₂ + b₂) = s + (b₁ + b₂)
  have hs : s₁ + s₂ = s := by
    dsimp [s₁, s₂, s]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact max_sub_add_reverse_eq_abs _ _
  rw [← hs]
  ring

end RectangularGrid

end CubeWulffV2
