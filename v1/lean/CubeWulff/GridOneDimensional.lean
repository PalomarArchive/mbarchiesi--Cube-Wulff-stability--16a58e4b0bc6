module

public import CubeWulff.GridClassical
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! One-dimensional geometry of a finite grid. -/

namespace CubeWulff.RectangularGrid

open MeasureTheory Set
open scoped symmDiff

/-- A nonempty order-convex collection of finite indices is precisely the
closed interval between its extreme indices. -/
theorem finset_eq_Icc_of_order_convex {k : ℕ} (J : Finset (Fin k))
    (hJ : J.Nonempty)
    (hconv : ∀ i j t : Fin k, i ∈ J → j ∈ J → i ≤ t → t ≤ j → t ∈ J) :
    J = Finset.Icc (J.min' hJ) (J.max' hJ) := by
  ext t
  constructor
  · intro ht
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le J t ht, Finset.le_max' J t ht⟩
  · intro ht
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp ht
    exact hconv _ _ _ (Finset.min'_mem J hJ) (Finset.max'_mem J hJ) htlo hthi

variable (G : RectangularGrid 1)

/-- The occupied indices in a nonempty consecutive block. -/
def block (lo hi : Fin (G.count 0)) : Finset G.Index :=
  Finset.univ.filter (fun a => lo ≤ a 0 ∧ a 0 ≤ hi)

def blockInterval (lo hi : Fin (G.count 0)) : Set (Space 1) :=
  Set.pi Set.univ (fun _ => Set.Ioo (G.cut 0 lo.castSucc) (G.cut 0 hi.succ))

theorem volume_block (lo hi : Fin (G.count 0)) (hle : lo ≤ hi) :
    (volume (G.realize (G.block lo hi))).toReal =
      G.cut 0 hi.succ - G.cut 0 lo.castSucc := by
  let f : ℕ → ℝ := fun j =>
    G.cut 0 ⟨min j (G.count 0), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hrewrite : (∑ a ∈ G.block lo hi, G.cellMass a) =
      ∑ j ∈ Finset.Icc lo.val hi.val, (f (j + 1) - f j) := by
    classical
    refine Finset.sum_bij (fun a _ => (a 0).val) ?_ ?_ ?_ ?_
    · intro a ha
      simpa [block] using ha
    · intro a _ b _ hab
      funext i
      fin_cases i
      exact Fin.ext hab
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hjbound : j < G.count 0 := lt_of_le_of_lt hj'.2 hi.isLt
      let a : G.Index := fun i => ⟨j, by fin_cases i; exact hjbound⟩
      refine ⟨a, ?_, rfl⟩
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj'
    · intro a ha
      have hbound : (a 0).val + 1 ≤ G.count 0 := Nat.succ_le_of_lt (a 0).isLt
      simp only [cellMass, Fin.prod_univ_one, width, upper, lower, f,
        Nat.min_eq_left (Nat.le_of_lt (a 0).isLt), Nat.min_eq_left hbound]
      congr 1
  rw [G.volume_realize_real, hrewrite, Finset.sum_Icc_sub hle f]
  have hlo : f lo.val = G.cut 0 lo.castSucc := by
    simp only [f, Nat.min_eq_left (Nat.le_of_lt lo.isLt)]
    congr 1
  have hhi : f (hi.val + 1) = G.cut 0 hi.succ := by
    simp only [f, Nat.min_eq_left (Nat.succ_le_of_lt hi.isLt)]
    congr 1
  rw [hlo, hhi]

theorem volume_blockInterval (lo hi : Fin (G.count 0)) :
    volume (G.blockInterval lo hi) =
      ENNReal.ofReal (G.cut 0 hi.succ - G.cut 0 lo.castSucc) := by
  rw [blockInterval, volume_pi_pi]
  simp [Real.volume_Ioo]

theorem realize_block_subset_interval (lo hi : Fin (G.count 0)) :
    G.realize (G.block lo hi) ⊆ G.blockInterval lo hi := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := G.mem_realize.mp hx
  have haa : lo ≤ a 0 ∧ a 0 ≤ hi := (Finset.mem_filter.mp ha).2
  have hxa0 : G.cut 0 (a 0).castSucc < x 0 ∧
      x 0 < G.cut 0 (a 0).succ := hxa 0 (Set.mem_univ 0)
  simp only [blockInterval, Set.mem_pi, Set.mem_univ, true_implies] at ⊢
  intro i
  fin_cases i
  constructor
  · have hfin : lo.castSucc ≤ (a 0).castSucc := by
      change lo.val ≤ (a 0).val
      exact haa.1
    exact lt_of_le_of_lt ((G.increasing 0).monotone hfin) hxa0.1
  · exact lt_of_lt_of_le hxa0.2
      ((G.increasing 0).monotone (by
        change (a 0).val + 1 ≤ hi.val + 1
        exact Nat.add_le_add_right haa.2 1))

/-- Every nonempty consecutive block of grid cells is an interval modulo its
finitely many cut endpoints. -/
theorem realize_block_ae_eq_interval (lo hi : Fin (G.count 0)) (hle : lo ≤ hi) :
    G.realize (G.block lo hi) =ᵐ[volume] G.blockInterval lo hi := by
  have hmass : (∑ a ∈ G.block lo hi, G.cellMass a) =
      G.cut 0 hi.succ - G.cut 0 lo.castSucc := by
    rw [← G.volume_realize_real]
    exact G.volume_block lo hi hle
  have hmeasure : volume (G.realize (G.block lo hi)) =
      volume (G.blockInterval lo hi) := by
    rw [G.volume_realize, G.volume_blockInterval, hmass]
  exact ae_eq_of_subset_of_measure_ge (G.realize_block_subset_interval lo hi)
    hmeasure.ge (G.measurableSet_realize _).nullMeasurableSet
    (by rw [G.volume_blockInterval]; exact ENNReal.ofReal_ne_top)

def occupiedLayers (A : Finset G.Index) : Finset (Fin (G.count 0)) :=
  Finset.univ.filter (fun j => G.join default j ∈ A)

theorem join_one (a : G.Index) : G.join default (a 0) = a := by
  funext i
  fin_cases i
  rfl

theorem occupiedLayers_nonempty (A : Finset G.Index) (hA : A.Nonempty) :
    (G.occupiedLayers A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨a 0, ?_⟩
  simpa only [occupiedLayers, Finset.mem_filter, Finset.mem_univ, true_and,
    G.join_one a] using ha

theorem occupiedLayers_order_convex (A : Finset G.Index)
    (hrun : GridFibers.runs (G.fiber A default) ≤ 1) :
    ∀ i j t : Fin (G.count 0),
      i ∈ G.occupiedLayers A → j ∈ G.occupiedLayers A →
      i ≤ t → t ≤ j → t ∈ G.occupiedLayers A := by
  intro i j t hi hj hit htj
  have hi' : (G.fiber A default).getD i.val false = true := by
    rw [G.fiber_getD]
    simp only [occupiedLayers, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    simp [hi]
  have hj' : (G.fiber A default).getD j.val false = true := by
    rw [G.fiber_getD]
    simp only [occupiedLayers, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    simp [hj]
  have ht' := GridFibers.single_run_convex hrun hit htj hi' hj'
  rw [G.fiber_getD] at ht'
  simpa only [occupiedLayers, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq] using ht'

theorem realize_one_run_ae_eq_interval (A : Finset G.Index)
    (hA : A.Nonempty) (hrun : GridFibers.runs (G.fiber A default) ≤ 1) :
    ∃ lo hi : Fin (G.count 0), lo ≤ hi ∧
      A = G.block lo hi ∧
      G.realize A =ᵐ[volume] G.blockInterval lo hi := by
  let J := G.occupiedLayers A
  have hJ : J.Nonempty := G.occupiedLayers_nonempty A hA
  have hconv := G.occupiedLayers_order_convex A hrun
  have hJeq := finset_eq_Icc_of_order_convex J hJ hconv
  let lo := J.min' hJ
  let hi := J.max' hJ
  have hle : lo ≤ hi := by
    have hmem : lo ∈ J := Finset.min'_mem J hJ
    rw [hJeq] at hmem
    exact (Finset.mem_Icc.mp hmem).2
  have hAblock : A = G.block lo hi := by
    ext a
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : a ∈ A ↔ a 0 ∈ J := by
      simp only [J, occupiedLayers, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [G.join_one]
    rw [hmem, hJeq]
    exact Finset.mem_Icc
  exact ⟨lo, hi, hle, hAblock, hAblock ▸ G.realize_block_ae_eq_interval lo hi hle⟩

theorem alpha_one_run_eq_zero (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1)
    (hrun : GridFibers.runs (G.fiber A default) ≤ 1) :
    alpha 1 (G.realize A) = 0 := by
  have hA : A.Nonempty := by
    by_contra hh
    have hnil := Finset.not_nonempty_iff_eq_empty.mp hh
    simp [hnil, realize] at hvol
  obtain ⟨lo, hi, hle, hblock, hae⟩ := G.realize_one_run_ae_eq_interval A hA hrun
  have hwidth : G.cut 0 hi.succ - G.cut 0 lo.castSucc = 1 := by
    have hv := G.volume_block lo hi hle
    rw [← hblock, hvol] at hv
    norm_num at hv
    exact hv.symm
  let z : Space 1 := fun _ => (G.cut 0 lo.castSucc + G.cut 0 hi.succ) / 2
  have hleft : z 0 - (1 / 2 : ℝ) = G.cut 0 lo.castSucc := by
    dsimp [z]
    linarith
  have hright : z 0 + (1 / 2 : ℝ) = G.cut 0 hi.succ := by
    dsimp [z]
    linarith
  have hcube : translatedCube 1 z = G.blockInterval lo hi := by
    rw [translatedCube_eq_pi]
    ext x
    simp only [blockInterval, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
    constructor
    · intro hx i
      fin_cases i
      simpa only [Fin.zero_eta, hleft, hright] using hx 0
    · intro hx i
      fin_cases i
      change z 0 - (1 / 2 : ℝ) < x 0 ∧ x 0 < z 0 + (1 / 2 : ℝ)
      rw [hleft, hright]
      exact hx 0
  have hae' : G.realize A =ᵐ[volume] translatedCube 1 z := by
    rwa [hcube]
  have hzero : volume (G.realize A ∆ translatedCube 1 z) = 0 :=
    measure_symmDiff_eq_zero_iff.mpr hae'
  have hupper := alpha_le_candidate 1 (G.realize A) z
  rw [hzero] at hupper
  norm_num at hupper
  exact le_antisymm hupper (alpha_nonneg 1 _)

/-- The one-dimensional base of the quantitative face-perimeter inequality. -/
theorem alpha_sq_le_four_face_deficit_one (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) :
    (alpha 1 (G.realize A)) ^ 2 ≤ 4 * (G.facePerimeter A - 1) := by
  by_cases hrun : GridFibers.runs (G.fiber A default) ≤ 1
  · rw [G.alpha_one_run_eq_zero A hvol hrun]
    have hv : 0 < (volume (G.realize A)).toReal := by rw [hvol]; norm_num
    have hp := G.facePerimeter_one_ge_one A hv
    nlinarith
  · have hr2 : 2 ≤ GridFibers.runs (G.fiber A default) := by omega
    have hp : 2 ≤ G.facePerimeter A := by
      rw [G.facePerimeter_one_eq_runs]
      exact_mod_cast hr2
    have ha := alpha_nonneg 1 (G.realize A)
    have hb := alpha_le_two 1 hvol
    nlinarith

end CubeWulff.RectangularGrid
