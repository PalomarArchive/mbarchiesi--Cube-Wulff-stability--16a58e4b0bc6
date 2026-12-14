module

public import CubeWulff.GridBoundary
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Actual horizontal slices of a rectangular grid, and their exposed faces. -/

namespace CubeWulff
namespace RectangularGrid

open MeasureTheory

variable {n : ℕ} (G : RectangularGrid (n + 1))

@[reducible] def baseGrid : RectangularGrid n where
  count i := G.count i.castSucc
  cut i := G.cut i.castSucc
  increasing i := G.increasing i.castSucc

theorem baseGrid_cellMass (b : G.BaseIndex) :
    (G.baseGrid).cellMass b = G.baseMass b := rfl

theorem baseGrid_width (b : G.BaseIndex) (i : Fin n) :
    (G.baseGrid).width b i = G.baseWidth b i := rfl

noncomputable def layerOccupancy (A : Finset G.Index) (j : G.LayerIndex) :
    Finset (G.baseGrid).Index := by
  classical
  exact Finset.univ.filter (fun b => G.join b j ∈ A)

theorem mem_layerOccupancy (A : Finset G.Index) (j : G.LayerIndex)
    (b : G.BaseIndex) : b ∈ G.layerOccupancy A j ↔ G.join b j ∈ A := by
  classical
  simp only [layerOccupancy, Finset.mem_filter, Finset.mem_univ, true_and]

theorem sectionMass_eq_baseVolume (A : Finset G.Index) (j : G.LayerIndex) :
    G.sectionMass A j = (volume ((G.baseGrid).realize (G.layerOccupancy A j))).toReal := by
  rw [(G.baseGrid).volume_realize_real]
  unfold sectionMass layerOccupancy
  simp [Finset.sum_filter]
  rfl

theorem horizontal_faceArea_join (b : G.BaseIndex) (j : G.LayerIndex) (i : Fin n) :
    G.faceArea (G.join b j) i.castSucc =
      (G.baseGrid).faceArea b i * G.layerWidth j := by
  have hfull : G.faceArea (G.join b j) i.castSucc *
      G.width (G.join b j) i.castSucc = G.cellMass (G.join b j) := by
    exact Finset.prod_erase_mul Finset.univ (fun t => G.width (G.join b j) t)
      (Finset.mem_univ _)
  have hbase : (G.baseGrid).faceArea b i * (G.baseGrid).width b i =
      (G.baseGrid).cellMass b := by
    exact Finset.prod_erase_mul Finset.univ (fun t => (G.baseGrid).width b t)
      (Finset.mem_univ _)
  have hwidth : G.width (G.join b j) i.castSucc = (G.baseGrid).width b i := by
    simp [width, upper, lower, join, baseGrid]
  rw [hwidth, G.cellMass_join] at hfull
  rw [G.baseGrid_cellMass] at hbase
  have heq : G.faceArea (G.join b j) i.castSucc * (G.baseGrid).width b i =
      ((G.baseGrid).faceArea b i * G.layerWidth j) * (G.baseGrid).width b i := by
    calc
      _ = G.baseMass b * G.layerWidth j := hfull
      _ = _ := by rw [← hbase]; ring
  exact (mul_right_cancel₀ (ne_of_gt (G.baseWidth_pos b i))) heq

theorem next_join_castSucc_iff (b c : G.BaseIndex) (j k : G.LayerIndex)
    (i : Fin n) :
    G.Next (G.join b j) (G.join c k) i.castSucc ↔
      j = k ∧ (G.baseGrid).Next b c i := by
  constructor
  · intro hn
    have hjk : j = k := by
      have hh := hn.2 (Fin.last n) (Ne.symm (Fin.castSucc_ne_last i))
      simpa [join] using hh
    have hnext : (G.baseGrid).Next b c i := by
      constructor
      · simpa [Next, join] using hn.1
      · intro t hti
        have hne : t.castSucc ≠ i.castSucc := by
          intro heq
          exact hti (Fin.castSucc_inj.mp heq)
        simpa [join] using hn.2 t.castSucc hne
    exact ⟨hjk, hnext⟩
  · rintro ⟨rfl, hnext⟩
    constructor
    · simpa [Next, join] using hnext.1
    · intro t hti
      cases t using Fin.lastCases with
      | last => simp [join]
      | cast t =>
        have hne : t ≠ i := by
          intro heq
          exact hti (congrArg Fin.castSucc heq)
        simpa [join] using hnext.2 t hne

theorem exists_next_join_castSucc_iff (A : Finset G.Index)
    (b : G.BaseIndex) (j : G.LayerIndex) (i : Fin n) :
    (∃ a ∈ A, G.Next (G.join b j) a i.castSucc) ↔
      ∃ c ∈ G.layerOccupancy A j, (G.baseGrid).Next b c i := by
  constructor
  · rintro ⟨a, ha, hn⟩
    let c : G.BaseIndex := Fin.init a
    let k : G.LayerIndex := a (Fin.last n)
    have hr : a = G.join c k := by
      simp [c, k, join]
    rw [hr] at ha hn
    obtain ⟨hjk, hb⟩ := (G.next_join_castSucc_iff b c j k i).mp hn
    rw [← hjk] at ha
    exact ⟨c, (G.mem_layerOccupancy A j c).mpr ha, hb⟩
  · rintro ⟨c, hc, hb⟩
    exact ⟨G.join c j, (G.mem_layerOccupancy A j c).mp hc,
      (G.next_join_castSucc_iff b c j j i).mpr ⟨rfl, hb⟩⟩

theorem exists_prev_join_castSucc_iff (A : Finset G.Index)
    (b : G.BaseIndex) (j : G.LayerIndex) (i : Fin n) :
    (∃ a ∈ A, G.Next a (G.join b j) i.castSucc) ↔
      ∃ c ∈ G.layerOccupancy A j, (G.baseGrid).Next c b i := by
  constructor
  · rintro ⟨a, ha, hn⟩
    let c : G.BaseIndex := Fin.init a
    let k : G.LayerIndex := a (Fin.last n)
    have hr : a = G.join c k := by
      simp [c, k, join]
    rw [hr] at ha hn
    obtain ⟨hkj, hb⟩ := (G.next_join_castSucc_iff c b k j i).mp hn
    rw [hkj] at ha
    exact ⟨c, (G.mem_layerOccupancy A j c).mpr ha, hb⟩
  · rintro ⟨c, hc, hb⟩
    exact ⟨G.join c j, (G.mem_layerOccupancy A j c).mp hc,
      (G.next_join_castSucc_iff c b j j i).mpr ⟨rfl, hb⟩⟩

noncomputable def horizontalFaceTerm (A : Finset G.Index) (a : G.Index) : ℝ := by
  classical
  exact ∑ i : Fin n, G.faceArea a i.castSucc *
    ((if ∃ c ∈ A, G.Next a c i.castSucc then 0 else 1) +
     (if ∃ c ∈ A, G.Next c a i.castSucc then 0 else 1))

noncomputable def baseFaceTerm (A : Finset G.Index) (j : G.LayerIndex)
    (b : G.BaseIndex) : ℝ := by
  classical
  exact ∑ i : Fin n, (G.baseGrid).faceArea b i *
    ((if ∃ c ∈ G.layerOccupancy A j, (G.baseGrid).Next b c i then 0 else 1) +
     (if ∃ c ∈ G.layerOccupancy A j, (G.baseGrid).Next c b i then 0 else 1))

theorem horizontalFaceTerm_join (A : Finset G.Index)
    (b : G.BaseIndex) (j : G.LayerIndex) :
    horizontalFaceTerm G A (G.join b j) =
      G.layerWidth j * baseFaceTerm G A j b := by
  classical
  unfold horizontalFaceTerm baseFaceTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [G.horizontal_faceArea_join]
  simp only [G.exists_next_join_castSucc_iff A b j i,
    G.exists_prev_join_castSucc_iff A b j i]
  ring

noncomputable def horizontalFaceSum (A : Finset G.Index) : ℝ :=
  ∑ a ∈ A, horizontalFaceTerm G A a

theorem sum_baseFaceTerm_eq_twice_basePerimeter (A : Finset G.Index)
    (j : G.LayerIndex) :
    (∑ b ∈ G.layerOccupancy A j, baseFaceTerm G A j b) =
      2 * (G.baseGrid).facePerimeter (G.layerOccupancy A j) := by
  classical
  unfold baseFaceTerm facePerimeter
  ring

theorem horizontalFaceSum_eq_slices (A : Finset G.Index) :
    horizontalFaceSum G A =
      ∑ j : G.LayerIndex, G.layerWidth j *
        (2 * (G.baseGrid).facePerimeter (G.layerOccupancy A j)) := by
  have hrewrite : (∑ a ∈ A, horizontalFaceTerm G A a) =
      ∑ a : G.Index, if a ∈ A then horizontalFaceTerm G A a else 0 := by simp
  unfold horizontalFaceSum
  rw [hrewrite, G.sum_cells]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ b : G.BaseIndex,
      if G.join b j ∈ A then horizontalFaceTerm G A (G.join b j) else 0) =
        ∑ b ∈ G.layerOccupancy A j, horizontalFaceTerm G A (G.join b j) := by
          classical
          simp [layerOccupancy, Finset.sum_filter]
    _ = ∑ b ∈ G.layerOccupancy A j,
        G.layerWidth j * baseFaceTerm G A j b := by
          apply Finset.sum_congr rfl
          intro b _
          exact G.horizontalFaceTerm_join A b j
    _ = G.layerWidth j *
        (∑ b ∈ G.layerOccupancy A j, baseFaceTerm G A j b) := by rw [Finset.mul_sum]
    _ = _ := by rw [G.sum_baseFaceTerm_eq_twice_basePerimeter]

/-- Exact decomposition of the concrete exposed-face perimeter into the
perimeters of the actual horizontal sections and the weighted vertical runs. -/
theorem facePerimeter_eq_slices_add_runs (A : Finset G.Index) :
    G.facePerimeter A =
      (∑ j : G.LayerIndex, G.layerWidth j *
        (G.baseGrid).facePerimeter (G.layerOccupancy A j)) +
      GridFibers.verticalPerimeter G.baseMass (G.fiber A) := by
  have hsplit : G.facePerimeter A =
      (G.horizontalFaceSum A + GridBoundary.verticalFaceSum G A) / 2 := by
    classical
    unfold facePerimeter horizontalFaceSum horizontalFaceTerm
      GridBoundary.verticalFaceSum GridBoundary.verticalFaceTerm
    simp_rw [Fin.sum_univ_castSucc]
    rw [← Finset.sum_add_distrib]
  rw [hsplit, G.horizontalFaceSum_eq_slices,
    GridBoundary.verticalFaceSum_eq_twice_verticalPerimeter]
  have hh : (∑ j : G.LayerIndex, G.layerWidth j *
      (2 * (G.baseGrid).facePerimeter (G.layerOccupancy A j))) =
      2 * (∑ j : G.LayerIndex, G.layerWidth j *
        (G.baseGrid).facePerimeter (G.layerOccupancy A j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hh]
  ring

end RectangularGrid
end CubeWulff
