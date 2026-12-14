module

public import CubeWulffV2.UniformGridNeighbor
public import CubeWulffV2.GridThresholdError

@[expose] public section

/-! The exterior cell layer of a uniform grid lies outside its inner box.
Its occupied mass is controlled by the actual tail mass of the original set. -/

namespace CubeWulffV2.RectangularGrid
open MeasureTheory Set

variable {n m : ℕ} {h : ℝ} (hh : 0 < h) (origin : Space n)

def uniformInnerBox : Set (Space n) :=
  Set.pi Set.univ (fun i => Set.Icc (origin i + h) (origin i + h * ((m : ℝ) - 1)))

noncomputable def uniformBoundaryIndices : Finset (uniform n m h hh origin).Index := by
  classical
  exact Finset.univ.filter fun a => ∃ i : Fin n, (a i).val = 0 ∨ (a i).val + 1 = m

theorem uniform_boundary_cell_disjoint_innerBox
    (a : (uniform n m h hh origin).Index)
    (ha : a ∈ uniformBoundaryIndices (m := m) hh origin) :
    Disjoint ((uniform n m h hh origin).cell a) (uniformInnerBox (m := m) (h := h) origin) := by
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hcell := hx i (Set.mem_univ i)
  have hbox := hy i (Set.mem_univ i)
  rcases hi with hlo | hhi
  · have hu : (uniform n m h hh origin).upper a i = origin i + h := by
      simp [upper, uniform, hlo]
    have hlt := hcell.2
    rw [hu] at hlt
    exact (not_lt_of_ge hbox.1) hlt
  · have hl : (uniform n m h hh origin).lower a i = origin i + h * ((m : ℝ) - 1) := by
      simp only [lower, uniform]
      have hcast : ((a i).val : ℝ) + 1 = m := by exact_mod_cast hhi
      change origin i + h * ((a i).val : ℝ) = _
      congr 1
      congr 1
      linarith
    have hgt := hcell.1
    rw [hl] at hgt
    exact (not_lt_of_ge hbox.2) hgt

/-- The complete boundary layer contributes only tail mass. -/
theorem uniform_boundary_occupiedMass_le {E : Set (Space n)}
    (hE : NullMeasurableSet E volume) (hEfin : volume E ≠ ⊤) :
    (∑ a ∈ uniformBoundaryIndices (m := m) hh origin,
      (uniform n m h hh origin).occupiedMass E a) ≤
      (volume (E \ uniformInnerBox (m := m) (h := h) origin)).toReal := by
  rw [(uniform n m h hh origin).sum_occupiedMass E hE hEfin]
  apply measureReal_mono
  · rintro x ⟨hxE, hxG⟩
    obtain ⟨a, ha, hxa⟩ := (uniform n m h hh origin).mem_realize.mp hxG
    exact ⟨hxE, fun hx => Set.disjoint_left.mp
      (uniform_boundary_cell_disjoint_innerBox hh origin a ha) hxa hx⟩
  · exact measure_ne_top_of_subset Set.sdiff_subset hEfin

end CubeWulffV2.RectangularGrid
