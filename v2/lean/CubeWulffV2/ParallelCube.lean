module

public import CubeWulffV2.ConcentrationGeometry

@[expose] public section

namespace CubeWulffV2
open MeasureTheory Set
open scoped Pointwise

/-- The Minkowski sum of two open cubes of positive side length. -/
theorem scaledCube_add_scaledCube (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (z w : Space n) :
    scaledCube n r z + scaledCube n s w = scaledCube n (r + s) (z + w) := by
  ext x
  constructor
  · rintro ⟨y, hy, v, hv, rfl⟩ i _
    have hi := hy i (mem_univ i)
    have hj := hv i (mem_univ i)
    change z i - r / 2 < y i ∧ y i < z i + r / 2 at hi
    change w i - s / 2 < v i ∧ v i < w i + s / 2 at hj
    change _ < y i + v i ∧ y i + v i < _
    simp only [Pi.add_apply]
    constructor <;> linarith
  · intro hx
    let d (i : Fin n) := (x i - (z i + w i)) / (r + s)
    have hrs := add_pos hr hs
    have hd i : -(1 / 2 : ℝ) < d i ∧ d i < 1 / 2 := by
      have hi := hx i (mem_univ i)
      change z i + w i - (r + s) / 2 < x i ∧ x i < z i + w i + (r + s) / 2 at hi
      exact ⟨(lt_div_iff₀ hrs).mpr (by linarith), (div_lt_iff₀ hrs).mpr (by linarith)⟩
    have hmem (c : Space n) {a : ℝ} (ha : 0 < a) :
        (fun i => c i + a * d i) ∈ scaledCube n a c := by
      intro i _
      have hlo := mul_lt_mul_of_pos_left (hd i).1 ha
      have hhi := mul_lt_mul_of_pos_left (hd i).2 ha
      change c i - a / 2 < c i + a * d i ∧ c i + a * d i < c i + a / 2
      constructor <;> linarith
    refine ⟨_, hmem z hr, _, hmem w hs, ?_⟩
    funext i
    change z i + r * d i + (w i + s * d i) = x i
    have he : d i * (r + s) = x i - (z i + w i) := div_mul_cancel₀ _ hrs.ne'
    linarith only [show (r + s) * d i = x i - (z i + w i) by rwa [mul_comm]]

theorem cubeExpansion_add (n : ℕ) (E : Set (Space n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    cubeExpansion n (cubeExpansion n E r) s = cubeExpansion n E (r + s) := by
  simp only [cubeExpansion, add_assoc, scaledCube_add_scaledCube n hr hs, add_zero]

/-- The parallel set uses the given representative at radius zero. -/
def parallelSet (n : ℕ) (E : Set (Space n)) (r : ℝ) : Set (Space n) :=
  if r = 0 then E else cubeExpansion n E r

@[simp] theorem parallelSet_zero (n : ℕ) (E : Set (Space n)) : parallelSet n E 0 = E := by
  simp [parallelSet]

theorem parallelSet_of_pos (n : ℕ) (E : Set (Space n)) {r : ℝ} (hr : 0 < r) :
    parallelSet n E r = cubeExpansion n E r := by
  simp [parallelSet, hr.ne']

theorem parallelSet_expand (n : ℕ) (E : Set (Space n)) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    cubeExpansion n (parallelSet n E u) (v - u) = parallelSet n E v := by
  rw [parallelSet_of_pos n E (hu.trans_lt huv)]
  rcases hu.eq_or_lt with h | h
  · subst u
    simp
  · rw [parallelSet_of_pos n E h, cubeExpansion_add n E h (sub_pos.mpr huv)]
    congr 1
    ring

theorem subset_cubeExpansion (n : ℕ) (E : Set (Space n)) {r : ℝ} (hr : 0 < r) :
    E ⊆ cubeExpansion n E r := by
  intro x hx
  refine ⟨x, hx, 0, ?_, add_zero _⟩
  intro i _
  change 0 - r / 2 < 0 ∧ 0 < 0 + r / 2
  constructor <;> linarith

theorem parallelSet_mono (n : ℕ) (E : Set (Space n)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    parallelSet n E u ⊆ parallelSet n E v := by
  rcases huv.eq_or_lt with rfl | h
  · rfl
  · rw [← parallelSet_expand n E hu h]
    exact subset_cubeExpansion n _ (sub_pos.mpr h)

end CubeWulffV2
