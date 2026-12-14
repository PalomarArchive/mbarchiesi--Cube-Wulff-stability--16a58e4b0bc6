module

public import CubeWulff.Asymmetry
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Induction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The vertical part of a rectangular cell complex is a finite Boolean matrix.
The following definitions and identities count actual occupied runs. -/

namespace CubeWulff

namespace GridFibers

def starts : Bool → List Bool → ℕ
  | _, [] => 0
  | previous, b :: bs => (if b = true ∧ previous = false then 1 else 0) + starts b bs

def jumps : Bool → List Bool → ℕ
  | previous, [] => if previous = true then 1 else 0
  | previous, b :: bs => (if b = previous then 0 else 1) + jumps b bs

def runs (bs : List Bool) : ℕ := starts false bs

theorem jumps_eq_twice_starts (bs : List Bool) (previous : Bool) :
    jumps previous bs = 2 * starts previous bs + if previous = true then 1 else 0 := by
  induction bs generalizing previous with
  | nil => simp [jumps, starts]
  | cons b bs ih =>
    cases previous <;> cases b <;> simp [jumps, starts, ih] <;> omega

theorem jumps_eq_twice_runs (bs : List Bool) : jumps false bs = 2 * runs bs := by
  simpa [runs] using jumps_eq_twice_starts bs false

theorem starts_false_eq_zero_iff (bs : List Bool) :
    starts false bs = 0 ↔ true ∉ bs := by
  induction bs with
  | nil => simp [starts]
  | cons b bs ih => cases b <;> simp [starts, ih]

theorem runs_pos_iff (bs : List Bool) : 0 < runs bs ↔ true ∈ bs := by
  simpa [runs, Nat.pos_iff_ne_zero] using not_congr (starts_false_eq_zero_iff bs)

theorem occupied_le_runs (bs : List Bool) :
    (if true ∈ bs then (1 : ℝ) else 0) ≤ (runs bs : ℝ) := by
  split_ifs with h
  · exact_mod_cast (runs_pos_iff bs).mpr h
  · positivity

theorem bad_le_excess (bs : List Bool) :
    (if 2 ≤ runs bs then (1 : ℝ) else 0) ≤
      (runs bs : ℝ) - if true ∈ bs then 1 else 0 := by
  by_cases hbad : 2 ≤ runs bs
  · have hh : (2 : ℝ) ≤ runs bs := by exact_mod_cast hbad
    by_cases hocc : true ∈ bs
    · simp only [ite_eq_left hbad, ite_eq_left hocc]
      linarith
    · simp only [ite_eq_left hbad, ite_eq_right hocc, sub_zero]
      linarith
  · simpa only [ite_eq_right hbad] using sub_nonneg.mpr (occupied_le_runs bs)

theorem getD_true_mem {bs : List Bool} {i : ℕ} (hi : bs.getD i false = true) :
    true ∈ bs := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl hi.symm)
    | succ i => exact List.mem_cons_of_mem b (ih hi)

theorem prefix_of_noStarts {bs : List Bool} (h : starts true bs = 0)
    {i j : ℕ} (hij : i ≤ j) (hj : bs.getD j false = true) :
    bs.getD i false = true := by
  induction bs generalizing i j with
  | nil => simp at hj
  | cons b bs ih =>
    cases b with
    | false =>
      have hempty : true ∉ bs := (starts_false_eq_zero_iff bs).mp (by simpa [starts] using h)
      cases j with
      | zero => simp at hj
      | succ j => exact (hempty (getD_true_mem hj)).elim
    | true =>
      cases i with
      | zero => rfl
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact ih (by simpa [starts] using h) (by omega) hj

theorem starts_false_le_true_add_one (bs : List Bool) :
    starts false bs ≤ starts true bs + 1 := by
  cases bs with
  | nil => simp [starts]
  | cons b bs => cases b <;> simp [starts, Nat.add_comm]

theorem runs_tail_le (b : Bool) (bs : List Bool) : runs bs ≤ runs (b :: bs) := by
  cases b
  · simp [runs, starts]
  · simpa [runs, starts, Nat.add_comm] using starts_false_le_true_add_one bs

/-- A fiber with at most one occupied run contains every intermediate layer
between any two occupied layers. This supplies the hull step of the anchor. -/
theorem single_run_convex {bs : List Bool} (h : runs bs ≤ 1)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : bs.getD i false = true) (hk : bs.getD k false = true) :
    bs.getD j false = true := by
  induction bs generalizing i j k with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      have hb : b = true := hi
      subst b
      have hs : starts true bs = 0 := by simpa [runs, starts] using h
      cases j with
      | zero => rfl
      | succ j =>
        cases k with
        | zero => omega
        | succ k => exact prefix_of_noStarts hs (by omega) hk
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k => exact ih ((runs_tail_le b bs).trans h) (by omega) (by omega) hi hk

def occupiedAt (bs : List Bool) (j : ℕ) : ℝ := if bs.getD j false = true then 1 else 0

theorem occupiedAt_nonneg (bs : List Bool) (j : ℕ) : 0 ≤ occupiedAt bs j := by
  unfold occupiedAt
  split_ifs <;> norm_num

theorem hull_pointwise (bs : List Bool) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    occupiedAt bs i + occupiedAt bs k ≤
      (if true ∈ bs then 1 else 0) + (if 2 ≤ runs bs then 1 else 0) + occupiedAt bs j := by
  by_cases hi : bs.getD i false = true
  · have hocc := getD_true_mem hi
    by_cases hk : bs.getD k false = true
    · by_cases hj : bs.getD j false = true
      · simp only [occupiedAt, ite_eq_left hi, ite_eq_left hk, ite_eq_left hj, ite_eq_left hocc]
        split_ifs <;> norm_num
      · have hbad : 2 ≤ runs bs := by
          by_contra hh
          exact hj (single_run_convex (by omega) hij hjk hi hk)
        simp only [occupiedAt, ite_eq_left hi, ite_eq_left hk, ite_eq_right hj, ite_eq_left hocc, ite_eq_left hbad]
        norm_num
    · simp only [occupiedAt, ite_eq_left hi, ite_eq_right hk, ite_eq_left hocc]
      split_ifs <;> norm_num
  · by_cases hk : bs.getD k false = true
    · have hocc := getD_true_mem hk
      simp only [occupiedAt, ite_eq_right hi, ite_eq_left hk, ite_eq_left hocc]
      split_ifs <;> norm_num
    · simp only [occupiedAt, ite_eq_right hi, ite_eq_right hk]
      split_ifs <;> norm_num

section Weighted

variable {ι : Type*} [Fintype ι]

noncomputable def unionMass (w : ι → ℝ) (fibers : ι → List Bool) : ℝ :=
  ∑ x, w x * if true ∈ fibers x then 1 else 0

noncomputable def verticalPerimeter (w : ι → ℝ) (fibers : ι → List Bool) : ℝ :=
  ∑ x, w x * (runs (fibers x) : ℝ)

noncomputable def badMass (w : ι → ℝ) (fibers : ι → List Bool) : ℝ :=
  ∑ x, w x * if 2 ≤ runs (fibers x) then 1 else 0

noncomputable def sectionMass (w : ι → ℝ) (fibers : ι → List Bool) (j : ℕ) : ℝ :=
  ∑ x, w x * occupiedAt (fibers x) j

noncomputable def outsideSectionMass (w : ι → ℝ) (fibers : ι → List Bool) (j : ℕ) : ℝ :=
  ∑ x, w x * if true ∈ fibers x ∧ (fibers x).getD j false ≠ true then 1 else 0

theorem sectionMass_nonneg (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) (j : ℕ) : 0 ≤ sectionMass w fibers j := by
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (occupiedAt_nonneg _ _))

theorem sectionMass_le_unionMass (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) (j : ℕ) : sectionMass w fibers j ≤ unionMass w fibers := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hw x)
  by_cases hj : (fibers x).getD j false = true
  · simp only [occupiedAt, ite_eq_left hj, ite_eq_left (getD_true_mem hj), le_refl]
  · simp only [occupiedAt, ite_eq_right hj]
    split_ifs <;> norm_num

theorem outsideSectionMass_eq_sub (w : ι → ℝ) (fibers : ι → List Bool) (j : ℕ) :
    outsideSectionMass w fibers j = unionMass w fibers - sectionMass w fibers j := by
  unfold outsideSectionMass unionMass sectionMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hj : (fibers x).getD j false = true
  · have hh : ¬(true ∈ fibers x ∧ (fibers x).getD j false ≠ true) := fun hh => hh.2 hj
    simp only [occupiedAt, ite_eq_right hh, ite_eq_left hj, ite_eq_left (getD_true_mem hj),
      mul_zero, mul_one, sub_self]
  · by_cases ho : true ∈ fibers x
    · simp only [occupiedAt, ite_eq_left (And.intro ho hj), ite_eq_left ho, ite_eq_right hj,
        mul_zero, mul_one, sub_zero]
    · have hh : ¬(true ∈ fibers x ∧ (fibers x).getD j false ≠ true) := fun hh => ho hh.1
      simp only [occupiedAt, ite_eq_right hh, ite_eq_right ho, ite_eq_right hj, mul_zero, sub_self]

/-- The high-layer hull estimate, before substituting the two sigma bounds. -/
theorem intermediate_mass_bound (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    sectionMass w fibers i + sectionMass w fibers k ≤
      unionMass w fibers + badMass w fibers + sectionMass w fibers j := by
  unfold sectionMass unionMass badMass
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (hull_pointwise (fibers x) hij hjk) (hw x)

theorem high_endpoints_hull (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    {M σ : ℝ} (hU : unionMass w fibers ≤ M + σ) (hbad : badMass w fibers ≤ σ)
    (hi : 3 * M / 4 < sectionMass w fibers i)
    (hk : 3 * M / 4 < sectionMass w fibers k) :
    M / 2 - 2 * σ ≤ sectionMass w fibers j := by
  have hh := intermediate_mass_bound w hw fibers hij hjk
  linarith

theorem unionMass_le_verticalPerimeter (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) : unionMass w fibers ≤ verticalPerimeter w fibers := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (occupied_le_runs (fibers x)) (hw x)

theorem badMass_le_excess (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) :
    badMass w fibers ≤ verticalPerimeter w fibers - unionMass w fibers := by
  unfold badMass verticalPerimeter unionMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  simpa only [mul_sub] using mul_le_mul_of_nonneg_left (bad_le_excess (fibers x)) (hw x)

/-- Both exceptional masses are controlled by `σ = Pᵥ - |R_*|`.
The selected section need not even be maximal for these two estimates. -/
theorem anchor_exceptional_controls (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) (j : ℕ) :
    outsideSectionMass w fibers j ≤ verticalPerimeter w fibers - sectionMass w fibers j ∧
    badMass w fibers ≤ verticalPerimeter w fibers - sectionMass w fibers j := by
  have hU := unionMass_le_verticalPerimeter w hw fibers
  have hj := sectionMass_le_unionMass w hw fibers j
  have hb := badMass_le_excess w hw fibers
  rw [outsideSectionMass_eq_sub]
  constructor <;> linarith

noncomputable def sectionDistance (w : ι → ℝ) (fibers : ι → List Bool) (i j : ℕ) : ℝ :=
  ∑ x, w x * |occupiedAt (fibers x) i - occupiedAt (fibers x) j|

/-- The symmetric-difference comparison with the anchor section, at the level
of actual Boolean occupancies and atom weights. -/
theorem sectionDistance_le_profile (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) (i j : ℕ) :
    sectionDistance w fibers i j ≤ sectionMass w fibers i - sectionMass w fibers j +
      2 * outsideSectionMass w fibers i := by
  have hpoint (bs : List Bool) :
      |occupiedAt bs i - occupiedAt bs j| ≤ occupiedAt bs i - occupiedAt bs j +
        2 * (if true ∈ bs ∧ bs.getD i false ≠ true then 1 else 0) := by
    by_cases hi : bs.getD i false = true
    · have hh : ¬(true ∈ bs ∧ bs.getD i false ≠ true) := fun h => h.2 hi
      simp only [occupiedAt, ite_eq_left hi, ite_eq_right hh]
      split_ifs <;> norm_num
    · by_cases hj : bs.getD j false = true
      · have hh := And.intro (getD_true_mem hj) hi
        simp only [occupiedAt, ite_eq_right hi, ite_eq_left hj, ite_eq_left hh]
        norm_num
      · simp only [occupiedAt, ite_eq_right hi, ite_eq_right hj]
        split_ifs <;> norm_num
  unfold sectionDistance sectionMass outsideSectionMass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hh := mul_le_mul_of_nonneg_left (hpoint (fibers x)) (hw x)
  nlinarith only [hh]

theorem sectionDistance_le_sigma (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fibers : ι → List Bool) (istar j : ℕ) {M σ : ℝ}
    (hanchor : sectionMass w fibers istar = M)
    (hσ : σ = verticalPerimeter w fibers - M) :
    sectionDistance w fibers istar j ≤ M - sectionMass w fibers j + 2 * σ := by
  have hd := sectionDistance_le_profile w hw fibers istar j
  have he := (anchor_exceptional_controls w hw fibers istar).1
  rw [hanchor] at hd he
  linarith

/-- The vertical exposed-face sum is twice the weighted number of runs. -/
theorem faceSum_eq_twice_verticalPerimeter (w : ι → ℝ) (fibers : ι → List Bool) :
    (∑ x, w x * (jumps false (fibers x) : ℝ)) = 2 * verticalPerimeter w fibers := by
  simp only [jumps_eq_twice_runs, Nat.cast_mul, Nat.cast_ofNat, verticalPerimeter]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Weighted

end GridFibers

end CubeWulff
