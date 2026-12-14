module

public import CubeWulff.GridSlicing
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Boundary counting for finite Boolean fibers, including both exterior
endpoints.  The indexed sum is the form occurring in exposed grid faces. -/

namespace CubeWulff
namespace GridBoundary

/-- The two exposed faces of one occupied layer, with its immediate
predecessor and successor included. -/
def localFaces (previous current next : Bool) : ℕ :=
  (if current = true ∧ previous = false then 1 else 0) +
    (if current = true ∧ next = false then 1 else 0)

def faceAt (previous : Bool) (bs : List Bool) (j : ℕ) : ℕ :=
  localFaces (if j = 0 then previous else bs.getD (j - 1) false)
    (bs.getD j false) (bs.getD (j + 1) false)

def faceCount (previous : Bool) (bs : List Bool) : ℕ :=
  ∑ j ∈ Finset.range bs.length, faceAt previous bs j

theorem faceAt_cons_succ (previous b : Bool) (bs : List Bool) (j : ℕ) :
    faceAt previous (b :: bs) (j + 1) = faceAt b bs j := by
  cases j with
  | zero => simp [faceAt]
  | succ j => simp [faceAt]

theorem faceCount_cons (previous b : Bool) (bs : List Bool) :
    faceCount previous (b :: bs) =
      localFaces previous b (bs.getD 0 false) + faceCount b bs := by
  unfold faceCount
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [faceAt_cons_succ]
  simp [faceAt, Nat.add_comm]

theorem faceCount_add_initial_drop (previous : Bool) (bs : List Bool) :
    faceCount previous bs +
      (if previous = true ∧ bs.getD 0 false = false then 1 else 0) =
        GridFibers.jumps previous bs := by
  induction bs generalizing previous with
  | nil => cases previous <;> simp [faceCount, GridFibers.jumps]
  | cons b bs ih =>
    rw [faceCount_cons]
    have hh := ih b
    cases bs with
    | nil =>
      cases previous <;> cases b <;>
        simp [faceCount, localFaces, GridFibers.jumps] at hh ⊢
    | cons c cs =>
      cases previous <;> cases b <;> cases c <;>
        simp [localFaces, GridFibers.jumps] at hh ⊢ <;> omega

theorem faceCount_eq_jumps (bs : List Bool) :
    faceCount false bs = GridFibers.jumps false bs := by
  simpa using faceCount_add_initial_drop false bs

theorem faceCount_eq_twice_runs (bs : List Bool) :
    faceCount false bs = 2 * GridFibers.runs bs := by
  rw [faceCount_eq_jumps, GridFibers.jumps_eq_twice_runs]

section ActualGrid

variable {n : ℕ} (G : RectangularGrid (n + 1))

theorem exists_next_join_last_iff (A : Finset G.Index)
    (b : G.BaseIndex) (j : G.LayerIndex) :
    (∃ a ∈ A, G.Next (G.join b j) a (Fin.last n)) ↔
      ∃ k : G.LayerIndex, G.join b k ∈ A ∧ j.val + 1 = k.val := by
  constructor
  · rintro ⟨a, ha, hn⟩
    let c : G.BaseIndex := Fin.init a
    let k : G.LayerIndex := a (Fin.last n)
    have hr : a = G.join c k := by
      simp [c, k, RectangularGrid.join]
    rw [hr] at ha hn
    obtain ⟨hbc, hjk⟩ := (G.next_join_last_iff b c j k).mp hn
    rw [← hbc] at ha
    exact ⟨k, ha, hjk⟩
  · rintro ⟨k, hk, hjk⟩
    exact ⟨G.join b k, hk, (G.next_join_last_iff b b j k).mpr ⟨rfl, hjk⟩⟩

theorem exists_prev_join_last_iff (A : Finset G.Index)
    (b : G.BaseIndex) (j : G.LayerIndex) :
    (∃ a ∈ A, G.Next a (G.join b j) (Fin.last n)) ↔
      ∃ k : G.LayerIndex, G.join b k ∈ A ∧ k.val + 1 = j.val := by
  constructor
  · rintro ⟨a, ha, hn⟩
    let c : G.BaseIndex := Fin.init a
    let k : G.LayerIndex := a (Fin.last n)
    have hr : a = G.join c k := by
      simp [c, k, RectangularGrid.join]
    rw [hr] at ha hn
    obtain ⟨hbc, hkj⟩ := (G.next_join_last_iff c b k j).mp hn
    rw [hbc] at ha
    exact ⟨k, ha, hkj⟩
  · rintro ⟨k, hk, hkj⟩
    exact ⟨G.join b k, hk, (G.next_join_last_iff b b k j).mpr ⟨rfl, hkj⟩⟩

theorem exists_next_join_last_iff_bit (A : Finset G.Index)
    (b : G.BaseIndex) (j : G.LayerIndex) :
    (∃ a ∈ A, G.Next (G.join b j) a (Fin.last n)) ↔
      (G.fiber A b).getD (j.val + 1) false = true := by
  rw [exists_next_join_last_iff G A b j]
  constructor
  · rintro ⟨k, hk, hjk⟩
    rw [hjk, G.fiber_getD]
    simpa using hk
  · intro hbit
    have hlt : j.val + 1 < G.count (Fin.last n) := by
      by_contra hh
      have hdef := List.getD_eq_default (G.fiber A b) false
        (show (G.fiber A b).length ≤ j.val + 1 by rw [G.fiber_length]; omega)
      rw [hdef] at hbit
      cases hbit
    let k : G.LayerIndex := ⟨j.val + 1, hlt⟩
    refine ⟨k, ?_, rfl⟩
    have hk : decide (G.join b k ∈ A) = true := by
      rw [← G.fiber_getD A b k]
      exact hbit
    simpa using hk

theorem exists_prev_join_last_iff_bit (A : Finset G.Index)
    (b : G.BaseIndex) (j : G.LayerIndex) :
    (∃ a ∈ A, G.Next a (G.join b j) (Fin.last n)) ↔
      0 < j.val ∧ (G.fiber A b).getD (j.val - 1) false = true := by
  rw [exists_prev_join_last_iff G A b j]
  constructor
  · rintro ⟨k, hk, hkj⟩
    have hpos : 0 < j.val := by omega
    have hidx : j.val - 1 = k.val := by omega
    refine ⟨hpos, ?_⟩
    rw [hidx, G.fiber_getD]
    simpa using hk
  · rintro ⟨hpos, hbit⟩
    have hlt : j.val - 1 < G.count (Fin.last n) := by omega
    let k : G.LayerIndex := ⟨j.val - 1, hlt⟩
    refine ⟨k, ?_, by dsimp [k]; omega⟩
    have hk : decide (G.join b k ∈ A) = true := by
      rw [← G.fiber_getD A b k]
      exact hbit
    simpa using hk

noncomputable def verticalFaceTerm (A : Finset G.Index) (a : G.Index) : ℝ := by
  classical
  exact G.faceArea a (Fin.last n) *
    ((if ∃ c ∈ A, G.Next a c (Fin.last n) then 0 else 1) +
      (if ∃ c ∈ A, G.Next c a (Fin.last n) then 0 else 1))

noncomputable def verticalFaceSum (A : Finset G.Index) : ℝ :=
  ∑ a ∈ A, verticalFaceTerm G A a

theorem vertical_face_pointwise (A : Finset G.Index)
    (b : G.BaseIndex) (j : G.LayerIndex) :
    (if G.join b j ∈ A then verticalFaceTerm G A (G.join b j) else 0) =
      G.baseMass b * (faceAt false (G.fiber A b) j.val : ℝ) := by
  classical
  unfold verticalFaceTerm
  let bs := G.fiber A b
  have hcur : bs.getD j.val false = decide (G.join b j ∈ A) := G.fiber_getD A b j
  have hnext := exists_next_join_last_iff_bit G A b j
  have hprev := exists_prev_join_last_iff_bit G A b j
  rw [G.faceArea_last_join]
  by_cases hj0 : j.val = 0
  · by_cases hc : G.join b j ∈ A
    · have hbit : bs.getD j.val false = true := by rw [hcur]; simp [hc]
      (cases hn : bs.getD (j.val + 1) false <;>
        simp only [List.getD_eq_getElem?_getD] at hbit hn <;>
        dsimp [bs] at hbit hn <;>
        rw [hj0] at hbit hn <;>
        simp [faceAt, localFaces, hj0, hc, hbit, hnext, hprev, hn])
      simp_all
      ring_nf
      simp
    · have hbit : bs.getD j.val false = false := by rw [hcur]; simp [hc]
      simp only [List.getD_eq_getElem?_getD] at hbit
      dsimp [bs] at hbit
      rw [hj0] at hbit
      simp [faceAt, localFaces, hj0, hc, hbit]
  · by_cases hc : G.join b j ∈ A
    · have hbit : bs.getD j.val false = true := by rw [hcur]; simp [hc]
      (cases hn : bs.getD (j.val + 1) false <;>
        cases hp : bs.getD (j.val - 1) false <;>
        simp only [List.getD_eq_getElem?_getD] at hbit hn hp <;>
        dsimp [bs] at hbit hn hp <;>
        simp [faceAt, localFaces, hj0, hc, hbit, hnext, hprev, hn, hp,
          Nat.pos_of_ne_zero hj0])
      simp_all
      ring_nf
      simp
    · have hbit : bs.getD j.val false = false := by rw [hcur]; simp [hc]
      simp only [List.getD_eq_getElem?_getD] at hbit
      dsimp [bs] at hbit
      simp [faceAt, localFaces, hj0, hc, hbit]

/-- The actual exposed vertical faces of a rectangular grid are twice the
weighted number of occupied runs of its Boolean fibers. -/
theorem verticalFaceSum_eq_twice_verticalPerimeter (A : Finset G.Index) :
    verticalFaceSum G A =
      2 * GridFibers.verticalPerimeter G.baseMass (G.fiber A) := by
  have hrewrite : (∑ a ∈ A, verticalFaceTerm G A a) =
      ∑ a : G.Index, if a ∈ A then verticalFaceTerm G A a else 0 := by simp
  unfold verticalFaceSum
  rw [hrewrite, G.sum_cells]
  simp_rw [vertical_face_pointwise G A]
  rw [Finset.sum_comm]
  unfold GridFibers.verticalPerimeter
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ j : G.LayerIndex, G.baseMass b * (faceAt false (G.fiber A b) j.val : ℝ)) =
        G.baseMass b * (∑ j : G.LayerIndex,
          (faceAt false (G.fiber A b) j.val : ℝ)) := by rw [Finset.mul_sum]
    _ = G.baseMass b * (faceCount false (G.fiber A b) : ℝ) := by
      congr 1
      simp [faceCount, Finset.sum_fin_eq_sum_range, G.fiber_length]
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.mem_range.mp hx]
    _ = 2 * (G.baseMass b * (GridFibers.runs (G.fiber A b) : ℝ)) := by
      rw [faceCount_eq_twice_runs]
      push_cast
      ring

end ActualGrid

end GridBoundary
end CubeWulff
