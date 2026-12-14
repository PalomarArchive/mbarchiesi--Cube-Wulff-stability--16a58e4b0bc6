module

public import CubeWulff.RectangularGrid
public import CubeWulff.GridFibers
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Exact slicing of an arbitrary rectangular grid along its last coordinate.
The vertical cuts are common to all transverse cells, as required by the
finite anchor argument. -/

namespace CubeWulff
namespace RectangularGrid

open MeasureTheory

variable {n : ℕ} (G : RectangularGrid (n + 1))

abbrev BaseIndex := (i : Fin n) → Fin (G.count i.castSucc)
abbrev LayerIndex := Fin (G.count (Fin.last n))

def join (b : G.BaseIndex) (j : G.LayerIndex) : G.Index := Fin.snoc b j

def indexEquiv : G.LayerIndex × G.BaseIndex ≃ G.Index :=
  Fin.snocEquiv (fun i => Fin (G.count i))

theorem indexEquiv_apply (j : G.LayerIndex) (b : G.BaseIndex) :
    G.indexEquiv (j, b) = G.join b j := rfl

def baseWidth (b : G.BaseIndex) (i : Fin n) : ℝ :=
  G.cut i.castSucc (b i).succ - G.cut i.castSucc (b i).castSucc

noncomputable def baseMass (b : G.BaseIndex) : ℝ := ∏ i, G.baseWidth b i

def layerWidth (j : G.LayerIndex) : ℝ :=
  G.cut (Fin.last n) j.succ - G.cut (Fin.last n) j.castSucc

theorem baseWidth_pos (b : G.BaseIndex) (i : Fin n) : 0 < G.baseWidth b i := by
  exact sub_pos.mpr (G.increasing i.castSucc Fin.castSucc_lt_succ)

theorem baseMass_nonneg (b : G.BaseIndex) : 0 ≤ G.baseMass b :=
  Finset.prod_nonneg (fun i _ => (G.baseWidth_pos b i).le)

theorem layerWidth_pos (j : G.LayerIndex) : 0 < G.layerWidth j := by
  exact sub_pos.mpr (G.increasing (Fin.last n) Fin.castSucc_lt_succ)

theorem cellMass_join (b : G.BaseIndex) (j : G.LayerIndex) :
    G.cellMass (G.join b j) = G.baseMass b * G.layerWidth j := by
  unfold RectangularGrid.cellMass
  rw [Fin.prod_univ_castSucc]
  simp only [RectangularGrid.width, RectangularGrid.upper, RectangularGrid.lower,
    join, Fin.snoc_castSucc, Fin.snoc_last, baseMass, baseWidth, layerWidth]

theorem sum_cells (f : G.Index → ℝ) :
    (∑ a : G.Index, f a) = ∑ j : G.LayerIndex, ∑ b : G.BaseIndex, f (G.join b j) := by
  calc
    _ = ∑ jb : G.LayerIndex × G.BaseIndex, f (G.indexEquiv jb) := by
      symm
      exact Fintype.sum_equiv G.indexEquiv _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type, indexEquiv_apply]

def fiber (A : Finset G.Index) (b : G.BaseIndex) : List Bool :=
  List.ofFn (fun j : G.LayerIndex => decide (G.join b j ∈ A))

theorem fiber_length (A : Finset G.Index) (b : G.BaseIndex) :
    (G.fiber A b).length = G.count (Fin.last n) := by
  simp [fiber]

theorem fiber_getD (A : Finset G.Index) (b : G.BaseIndex) (j : G.LayerIndex) :
    (G.fiber A b).getD j.val false = decide (G.join b j ∈ A) := by
  rw [List.getD_eq_getElem (G.fiber A b) false (by simp [G.fiber_length])]
  simp [fiber]

noncomputable def sectionMass (A : Finset G.Index) (j : G.LayerIndex) : ℝ :=
  ∑ b : G.BaseIndex, G.baseMass b * if G.join b j ∈ A then 1 else 0

theorem sectionMass_nonneg (A : Finset G.Index) (j : G.LayerIndex) :
    0 ≤ G.sectionMass A j := by
  unfold sectionMass
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg (G.baseMass_nonneg b)
  split_ifs <;> norm_num

theorem sectionMass_eq_fiberMass (A : Finset G.Index) (j : G.LayerIndex) :
    G.sectionMass A j = GridFibers.sectionMass G.baseMass (G.fiber A) j.val := by
  unfold sectionMass GridFibers.sectionMass GridFibers.occupiedAt
  apply Finset.sum_congr rfl
  intro b _
  rw [G.fiber_getD]
  simp

theorem volume_realize_slices (A : Finset G.Index) :
    (volume (G.realize A)).toReal =
      ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j := by
  rw [G.volume_realize_real]
  have hrewrite : (∑ a ∈ A, G.cellMass a) =
      ∑ a : G.Index, if a ∈ A then G.cellMass a else 0 := by simp
  rw [hrewrite, G.sum_cells]
  apply Finset.sum_congr rfl
  intro j _
  unfold sectionMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : G.join b j ∈ A
  · simp only [ite_eq_left hb, mul_one]
    rw [G.cellMass_join]
    ring
  · simp [hb]

theorem normalized_layer_mass (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) :
    (∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j) = 1 := by
  have hh := G.volume_realize_slices A
  rw [hvol] at hh
  norm_num at hh
  exact hh.symm

/-- The deficit in the anchored section is exactly the weighted variance-like
quantity used by the finite anchor estimate. -/
theorem normalized_eta_identity (A : Finset G.Index) (M : ℝ)
    (hvol : volume (G.realize A) = 1) :
    M - (∑ j : G.LayerIndex,
      G.layerWidth j * G.sectionMass A j * G.sectionMass A j) =
      ∑ j : G.LayerIndex,
        G.layerWidth j * G.sectionMass A j * (M - G.sectionMass A j) := by
  have hmass := G.normalized_layer_mass A hvol
  calc
    M - (∑ j : G.LayerIndex,
      G.layerWidth j * G.sectionMass A j * G.sectionMass A j) =
        M * (∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j) -
          ∑ j : G.LayerIndex,
            G.layerWidth j * G.sectionMass A j * G.sectionMass A j := by rw [hmass, mul_one]
    _ = ∑ j : G.LayerIndex,
        G.layerWidth j * G.sectionMass A j * (M - G.sectionMass A j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- A face orthogonal to the last coordinate has exactly the transverse
cell's area, even when the cuts are nonuniform. -/
theorem faceArea_last_join (b : G.BaseIndex) (j : G.LayerIndex) :
    G.faceArea (G.join b j) (Fin.last n) = G.baseMass b := by
  have hprod : G.faceArea (G.join b j) (Fin.last n) *
      G.width (G.join b j) (Fin.last n) = G.cellMass (G.join b j) := by
    exact Finset.prod_erase_mul Finset.univ (fun i => G.width (G.join b j) i)
      (Finset.mem_univ _)
  have hwidth : G.width (G.join b j) (Fin.last n) = G.layerWidth j := by
    simp [width, upper, lower, join, layerWidth]
  rw [hwidth, G.cellMass_join] at hprod
  exact (mul_right_cancel₀ (ne_of_gt (G.layerWidth_pos j))) hprod

/-- `Next` in the last coordinate is exactly a neighboring pair of layers
over the same transverse cell. -/
theorem next_join_last_iff (b c : G.BaseIndex) (j k : G.LayerIndex) :
    G.Next (G.join b j) (G.join c k) (Fin.last n) ↔
      b = c ∧ j.val + 1 = k.val := by
  constructor
  · intro hn
    have hjk : j.val + 1 = k.val := by
      simpa [Next, join] using hn.1
    have hbc : b = c := by
      funext i
      have hi := hn.2 i.castSucc (Fin.castSucc_ne_last i)
      simpa [join] using hi
    exact ⟨hbc, hjk⟩
  · rintro ⟨rfl, hjk⟩
    constructor
    · simpa [join] using hjk
    · intro i hi
      cases i using Fin.lastCases with
      | last => exact (hi rfl).elim
      | cast i => simp [join]

end RectangularGrid
end CubeWulff
