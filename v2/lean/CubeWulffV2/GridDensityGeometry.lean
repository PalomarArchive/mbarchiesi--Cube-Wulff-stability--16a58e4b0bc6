module

public import CubeWulffV2.UniformGridNeighbor
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! Finite half-open tiling of a uniform grid's bounding box. -/

namespace CubeWulffV2
namespace RectangularGrid

open Set MeasureTheory

variable {n m : ℕ} {h : ℝ} (hh : 0 < h) (origin : Space n)

def uniformHalfCell (a : (uniform n m h hh origin).Index) : Set (Space n) :=
  Set.pi Set.univ (fun i => Set.Ico
    ((uniform n m h hh origin).lower a i)
    ((uniform n m h hh origin).upper a i))

theorem uniform_half_cells_cover_box :
    (Set.pi Set.univ (fun i : Fin n =>
      Set.Ico (origin i) (origin i + h * (m : ℝ)))) ⊆
      ⋃ a : (uniform n m h hh origin).Index, uniformHalfCell hh origin a := by
  intro x hx
  have hcoord (i : Fin n) : ∃ a : Fin m,
      x i ∈ Set.Ico (origin i + h * (a.val : ℝ))
        (origin i + h * ((a.val : ℝ) + 1)) := by
    let f : ℕ → ℝ := fun k => origin i + h * (k : ℝ)
    have hi : x i ∈ Set.Ico (f 0) (f m) := by
      simpa [f] using hx i (Set.mem_univ i)
    have hcover := Ico_subset_biUnion_Ico m f hi
    simp only [Set.mem_iUnion] at hcover
    obtain ⟨k, hk, hmem⟩ := hcover
    refine ⟨⟨k, Finset.mem_range.mp hk⟩, ?_⟩
    simpa [f, Nat.cast_add, Nat.cast_one, mul_add] using hmem
  classical
  choose a ha using hcoord
  refine Set.mem_iUnion.mpr ⟨a, ?_⟩
  intro i _
  simpa [uniformHalfCell, uniform, lower, upper, Fin.val_succ,
    Nat.cast_add, Nat.cast_one, mul_add] using ha i

theorem uniform_half_cells_subset_box :
    (⋃ a : (uniform n m h hh origin).Index, uniformHalfCell hh origin a) ⊆
      Set.pi Set.univ (fun i : Fin n =>
        Set.Ico (origin i) (origin i + h * (m : ℝ))) := by
  intro x hx i _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  have hai := ha i (Set.mem_univ i)
  simp only [Set.mem_Ico, lower, upper, uniform, Fin.val_succ, Nat.cast_add,
    Nat.cast_one] at hai
  constructor
  · have hz : 0 ≤ ((a i).val : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hle : (((a i).val : ℝ) + 1) ≤ (m : ℝ) := by
      exact_mod_cast (a i).isLt
    nlinarith

theorem uniform_half_cells_eq_box :
    (⋃ a : (uniform n m h hh origin).Index, uniformHalfCell hh origin a) =
      Set.pi Set.univ (fun i : Fin n =>
        Set.Ico (origin i) (origin i + h * (m : ℝ))) :=
  Set.Subset.antisymm (uniform_half_cells_subset_box hh origin)
    (uniform_half_cells_cover_box hh origin)

theorem uniformHalfCell_ae_cell
    (a : (uniform n m h hh origin).Index) :
    uniformHalfCell hh origin a =ᵐ[volume]
      (uniform n m h hh origin).cell a := by
  unfold uniformHalfCell cell
  exact (Measure.pi_Ico_ae_eq_pi_Icc).trans
    (Measure.pi_Ioo_ae_eq_pi_Icc).symm

def uniformHalfRealize (B : Finset (uniform n m h hh origin).Index) :
    Set (Space n) := ⋃ a ∈ B, uniformHalfCell hh origin a

theorem uniformHalfRealize_ae_realize
    (B : Finset (uniform n m h hh origin).Index) :
    uniformHalfRealize hh origin B =ᵐ[volume]
      (uniform n m h hh origin).realize B := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [uniformHalfRealize, realize]
  | @insert a B hab ih =>
    simpa [uniformHalfRealize, realize, Finset.set_biUnion_insert] using
      (ae_eq_set_union (uniformHalfCell_ae_cell hh origin a) ih)

/-- Select precisely the half-open grid cells meeting a compact core. -/
noncomputable def uniformCoreCells (K : Set (Space n)) :
    Finset (uniform n m h hh origin).Index := by
  classical
  exact Finset.univ.filter fun a => (K ∩ uniformHalfCell hh origin a).Nonempty

theorem mem_uniformCoreCells (K : Set (Space n))
    (a : (uniform n m h hh origin).Index) :
    a ∈ uniformCoreCells hh origin K ↔
      (K ∩ uniformHalfCell hh origin a).Nonempty := by
  classical
  simp [uniformCoreCells]

/-- A fine finite grid traps a compact core between its selected cells and
an open envelope, provided the grid's half-open box contains the core. -/
theorem uniform_core_cells_sandwich (K U : Set (Space n))
    {δ : ℝ} (_hδ : 0 < δ) (hhδ : h ≤ δ)
    (hbuffer : Metric.cthickening δ K ⊆ U)
    (hbox : K ⊆ Set.pi Set.univ (fun i : Fin n =>
      Set.Ico (origin i) (origin i + h * (m : ℝ)))) :
    K ⊆ uniformHalfRealize (m := m) hh origin
      (uniformCoreCells (m := m) hh origin K) ∧
      uniformHalfRealize (m := m) hh origin
        (uniformCoreCells (m := m) hh origin K) ⊆ U := by
  constructor
  · intro x hx
    have hxall := uniform_half_cells_cover_box hh origin (hbox hx)
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hxall
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨?_, hxa⟩⟩
    exact (mem_uniformCoreCells hh origin K a).mpr ⟨x, hx, hxa⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := by simpa [uniformHalfRealize] using hx
    obtain ⟨y, hyK, hya⟩ := (mem_uniformCoreCells hh origin K a).mp ha
    have hdist : dist x y ≤ h := (dist_pi_le_iff hh.le).mpr (by
      intro i
      have hxi := hxa i (Set.mem_univ i)
      have hyi := hya i (Set.mem_univ i)
      change (uniform n m h hh origin).lower a i ≤ x i ∧
        x i < (uniform n m h hh origin).upper a i at hxi
      change (uniform n m h hh origin).lower a i ≤ y i ∧
        y i < (uniform n m h hh origin).upper a i at hyi
      rw [Real.dist_eq]
      have hw := uniform_width m h hh origin a i
      unfold width at hw
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    exact hbuffer (Metric.mem_cthickening_of_dist_le x y δ K hyK
      (hdist.trans hhδ))

end RectangularGrid
end CubeWulffV2
