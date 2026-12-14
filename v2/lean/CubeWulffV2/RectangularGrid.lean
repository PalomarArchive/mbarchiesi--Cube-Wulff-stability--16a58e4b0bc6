module

public import CubeWulffV2.Target
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Finite rectangular grids with arbitrary real cuts.  Occupied cells are
realized as actual subsets of Euclidean space.  The exposed-face quantity is
defined independently of the distributional perimeter; equality between the
two is not assumed. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

structure RectangularGrid (n : ℕ) where
  count : Fin n → ℕ
  cut : (i : Fin n) → Fin (count i + 1) → ℝ
  increasing : ∀ i, StrictMono (cut i)

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

abbrev Index := (i : Fin n) → Fin (G.count i)

def lower (a : G.Index) (i : Fin n) : ℝ := G.cut i (a i).castSucc
def upper (a : G.Index) (i : Fin n) : ℝ := G.cut i (a i).succ
def width (a : G.Index) (i : Fin n) : ℝ := G.upper a i - G.lower a i

theorem lower_lt_upper (a : G.Index) (i : Fin n) : G.lower a i < G.upper a i := by
  apply G.increasing i
  exact Fin.castSucc_lt_succ

theorem width_pos (a : G.Index) (i : Fin n) : 0 < G.width a i :=
  sub_pos.mpr (G.lower_lt_upper a i)

def cell (a : G.Index) : Set (Space n) :=
  Set.pi Set.univ (fun i => Set.Ioo (G.lower a i) (G.upper a i))

noncomputable def cellMass (a : G.Index) : ℝ := ∏ i, G.width a i

def realize (A : Finset G.Index) : Set (Space n) := ⋃ a ∈ A, G.cell a

theorem measurableSet_cell (a : G.Index) : MeasurableSet (G.cell a) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)

theorem measurableSet_realize (A : Finset G.Index) : MeasurableSet (G.realize A) := by
  exact Finset.measurableSet_biUnion A (fun a _ => G.measurableSet_cell a)

theorem volume_cell (a : G.Index) : volume (G.cell a) = ENNReal.ofReal (G.cellMass a) := by
  rw [cell, volume_pi_pi, cellMass, ENNReal.ofReal_prod_of_nonneg]
  · simp [Real.volume_Ioo, width]
  · intro i _
    exact (G.width_pos a i).le

theorem cellMass_nonneg (a : G.Index) : 0 ≤ G.cellMass a := by
  exact Finset.prod_nonneg (fun i _ => (G.width_pos a i).le)

theorem volume_cell_real (a : G.Index) : (volume (G.cell a)).toReal = G.cellMass a := by
  rw [volume_cell, ENNReal.toReal_ofReal (G.cellMass_nonneg a)]

theorem cells_disjoint {a b : G.Index} (hab : a ≠ b) : Disjoint (G.cell a) (G.cell b) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra hh
    push Not at hh
    exact hab (funext hh)
  rw [Set.disjoint_left]
  intro x hxa hxb
  have ha := hxa i (Set.mem_univ i)
  have hb := hxb i (Set.mem_univ i)
  rcases lt_or_gt_of_ne hi with hi | hi
  · have hcut : G.upper a i ≤ G.lower b i := by
      apply (G.increasing i).monotone
      change (a i).val + 1 ≤ (b i).val
      exact hi
    exact (not_lt_of_ge hcut) (lt_trans hb.1 ha.2)
  · have hcut : G.upper b i ≤ G.lower a i := by
      apply (G.increasing i).monotone
      change (b i).val + 1 ≤ (a i).val
      exact hi
    exact (not_lt_of_ge hcut) (lt_trans ha.1 hb.2)

theorem volume_realize (A : Finset G.Index) :
    volume (G.realize A) = ENNReal.ofReal (∑ a ∈ A, G.cellMass a) := by
  classical
  rw [realize, measure_biUnion_finset]
  · simp_rw [G.volume_cell]
    exact (ENNReal.ofReal_sum_of_nonneg (fun a _ => G.cellMass_nonneg a)).symm
  · intro a _ b _ hab
    exact G.cells_disjoint hab
  · intro a _
    exact G.measurableSet_cell a

theorem volume_realize_ne_top (A : Finset G.Index) : volume (G.realize A) ≠ ⊤ := by
  rw [G.volume_realize]
  exact ENNReal.ofReal_ne_top

theorem volume_realize_real (A : Finset G.Index) :
    (volume (G.realize A)).toReal = ∑ a ∈ A, G.cellMass a := by
  rw [G.volume_realize, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg (fun a _ => G.cellMass_nonneg a)

theorem index_unique {a b : G.Index} {x : Space n}
    (ha : x ∈ G.cell a) (hb : x ∈ G.cell b) : a = b := by
  by_contra hne
  exact Set.disjoint_left.mp (G.cells_disjoint hne) ha hb

theorem mem_realize {A : Finset G.Index} {x : Space n} :
    x ∈ G.realize A ↔ ∃ a ∈ A, x ∈ G.cell a := by
  simp [realize]

theorem realize_symmDiff (A B : Finset G.Index) :
    G.realize (A ∆ B) = G.realize A ∆ G.realize B := by
  classical
  ext x
  simp only [G.mem_realize, Set.mem_symmDiff, Finset.mem_symmDiff]
  constructor
  · rintro ⟨a, ha | ha, hxa⟩
    · refine Or.inl ⟨⟨a, ha.1, hxa⟩, ?_⟩
      rintro ⟨b, hb, hxb⟩
      exact ha.2 ((G.index_unique hxa hxb).symm ▸ hb)
    · refine Or.inr ⟨⟨a, ha.1, hxa⟩, ?_⟩
      rintro ⟨b, hb, hxb⟩
      exact ha.2 ((G.index_unique hxa hxb).symm ▸ hb)
  · rintro (⟨⟨a, ha, hxa⟩, hnot⟩ | ⟨⟨a, ha, hxa⟩, hnot⟩)
    · exact ⟨a, Or.inl ⟨ha, fun hb => hnot ⟨a, hb, hxa⟩⟩, hxa⟩
    · exact ⟨a, Or.inr ⟨ha, fun hb => hnot ⟨a, hb, hxa⟩⟩, hxa⟩

theorem symmetricDifference_eq_sum (A B : Finset G.Index) :
    (volume (G.realize A ∆ G.realize B)).toReal = ∑ a ∈ A ∆ B, G.cellMass a := by
  rw [← G.realize_symmDiff, G.volume_realize_real]

/-- The two adjacent indices share a face orthogonal to coordinate `i`. -/
def Next (a b : G.Index) (i : Fin n) : Prop :=
  (a i).val + 1 = (b i).val ∧ ∀ j, j ≠ i → a j = b j

noncomputable def faceArea (a : G.Index) (i : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, G.width a j

/-- Half the sum of the areas of all exposed faces.  Internal faces are omitted
on both sides of each adjacent occupied pair. -/
noncomputable def facePerimeter (A : Finset G.Index) : ℝ := by
  classical
  exact (∑ a ∈ A, ∑ i : Fin n, G.faceArea a i *
    ((if ∃ b ∈ A, G.Next a b i then 0 else 1) +
     (if ∃ b ∈ A, G.Next b a i then 0 else 1))) / 2

theorem faceArea_nonneg (a : G.Index) (i : Fin n) : 0 ≤ G.faceArea a i := by
  exact Finset.prod_nonneg (fun j _ => (G.width_pos a j).le)

theorem facePerimeter_nonneg (A : Finset G.Index) : 0 ≤ G.facePerimeter A := by
  classical
  unfold facePerimeter
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (G.faceArea_nonneg a i)
  split_ifs <;> norm_num

end RectangularGrid

end CubeWulffV2
