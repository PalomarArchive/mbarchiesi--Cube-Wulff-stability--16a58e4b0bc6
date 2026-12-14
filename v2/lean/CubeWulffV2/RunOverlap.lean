module

public import CubeWulffV2.RunBasics
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! The averaging argument of Lemma 3 on a rectangular grid, equations (31) and (32). -/

namespace CubeWulffV2

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

/-- Probability weight on cells of `A` for choosing a run in direction `i`. -/
noncomputable def runWeight (A : Finset G.Index) (i : Fin n) (c : G.Index) : ℝ :=
  G.cellMass c / G.runLength A c i / G.runArea A i

/-- Product probability weight on `n`-tuples of cells of `A`. -/
noncomputable def tupleWeight (A : Finset G.Index) (C : Fin n → G.Index) : ℝ :=
  ∏ i, G.runWeight A i (C i)

theorem runWeight_pos {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1)
    {c : G.Index} (hc : c ∈ A) (i : Fin n) :
    0 < G.runWeight A i c :=
  div_pos (div_pos (G.cellMass_pos c) (G.runLength_pos hc i)) (G.runArea_pos hA i)

theorem sum_runWeight {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) (i : Fin n) :
    ∑ c ∈ A, G.runWeight A i c = 1 := by
  unfold runWeight
  rw [← Finset.sum_div, ← runArea]
  exact div_self (G.runArea_pos hA i).ne'

theorem tupleWeight_pos {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1)
    {C : Fin n → G.Index} (hC : ∀ i, C i ∈ A) :
    0 < G.tupleWeight A C :=
  Finset.prod_pos (fun i _ => G.runWeight_pos hA (hC i) i)

theorem sum_tupleWeight {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) :
    ∑ C ∈ Fintype.piFinset (fun _ : Fin n => A), G.tupleWeight A C = 1 := by
  unfold tupleWeight
  rw [Finset.sum_prod_piFinset]
  simp [G.sum_runWeight hA]

open Classical in
theorem sum_cellMass_div_runLength_filter_mem_run
    (A : Finset G.Index) (c : G.Index) (i : Fin n) :
    ∑ d ∈ A.filter (fun d => c i ∈ G.run A d i), G.cellMass d / G.runLength A d i =
      G.marginal A {i} c := by
  have hmarg : G.marginal A {i} c = ∑ c' ∈ A.filter (fun c' => c' i = c i), G.faceArea c' i := by
    unfold marginal faceArea
    refine Finset.sum_congr ?_ (fun c' _ => Finset.prod_congr ?_ (fun _ _ => rfl))
    · ext c'
      simp
    · ext k
      simp
  rw [hmarg, ← Finset.sum_fiberwise_of_maps_to
    (g := fun d => Function.update d i (c i))
    (t := A.filter (fun c' => c' i = c i))]
  · refine Finset.sum_congr rfl (fun c' hc' => ?_)
    rw [Finset.mem_filter] at hc'
    rcases hc' with ⟨hc'A, hc'i⟩
    have hbij :
        ∑ d ∈ (A.filter (fun d => c i ∈ G.run A d i)).filter
            (fun d => Function.update d i (c i) = c'),
          G.cellMass d / G.runLength A d i =
        ∑ m' ∈ Finset.univ.filter (fun m' => c i ∈ G.run A (Function.update c' i m') i),
          G.faceArea c' i * (G.stepWidth i m' / G.runLength A (Function.update c' i m') i) := by
      refine Finset.sum_nbij' (fun d => d i) (fun m' => Function.update c' i m') ?_ ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rcases hd with ⟨⟨_, hrun⟩, hupd⟩
        have hd_eq : Function.update c' i (d i) = d := by
          rw [← hupd, Function.update_idem, Function.update_eq_self]
        rwa [hd_eq]
      · intro m' hm'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm' ⊢
        refine ⟨⟨G.mem_of_mem_run hm', hm'⟩, ?_⟩
        rw [Function.update_idem, ← hc'i, Function.update_eq_self]
      · intro d hd
        simp only [Finset.mem_filter] at hd
        rw [← hd.2, Function.update_idem, Function.update_eq_self]
      · intro m' _
        exact Function.update_self i m' c'
      · intro d hd
        simp only [Finset.mem_filter] at hd
        have hd_eq : Function.update c' i (d i) = d := by
          rw [← hd.2, Function.update_idem, Function.update_eq_self]
        have hface : G.faceArea c' i = G.faceArea d i := by
          rw [← hd.2, G.faceArea_update]
        rw [hd_eq, hface, G.cellMass_eq_stepWidth_mul_faceArea d i]
        ring
    rw [hbij, ← Finset.mul_sum, G.sum_stepWidth_div_runLength A c' i (c i)]
    have hmem : Function.update c' i (c i) ∈ A := by
      rwa [← hc'i, Function.update_eq_self]
    simp [hmem]
  · intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨G.update_mem_of_mem_run hd.2, Function.update_self i (c i) d⟩

open Classical in
theorem sum_runWeight_ite_mem_run
    (A : Finset G.Index) (c : G.Index) (i : Fin n) :
    ∑ d ∈ A, (if c i ∈ G.run A d i then G.runWeight A i d else 0) =
      G.marginal A {i} c / G.runArea A i := by
  rw [← Finset.sum_filter]
  unfold runWeight
  rw [← Finset.sum_div, G.sum_cellMass_div_runLength_filter_mem_run]

open Classical in
theorem sum_tupleWeight_mul_boxMass (A : Finset G.Index) :
    ∑ C ∈ Fintype.piFinset (fun _ : Fin n => A), G.tupleWeight A C * G.boxMass A C =
      ∑ c ∈ A, G.cellMass c * ∏ i, (G.marginal A {i} c / G.runArea A i) := by
  have hbox : ∀ C : Fin n → G.Index,
      G.tupleWeight A C * G.boxMass A C =
        ∑ c ∈ A, G.cellMass c *
          ∏ i, (if c i ∈ G.run A (C i) i then G.runWeight A i (C i) else 0) := by
    intro C
    unfold boxMass tupleWeight
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Fintype.prod_ite_zero]
    split_ifs <;> ring
  simp_rw [hbox]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.mul_sum,
    Finset.sum_prod_piFinset A (fun i d => if c i ∈ G.run A d i then G.runWeight A i d else 0)]
  simp_rw [G.sum_runWeight_ite_mem_run]

theorem exp_neg_entropyS_sub_entropyT_le_sum_boxMass
    {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) :
    Real.exp (-G.entropyS A - G.entropyT A) ≤
      ∑ C ∈ Fintype.piFinset (fun _ : Fin n => A), G.tupleWeight A C * G.boxMass A C := by
  rw [G.sum_tupleWeight_mul_boxMass]
  let X : G.Index → ℝ := fun c => ∑ i, (Real.log (G.marginal A {i} c) - Real.log (G.runArea A i))
  let μ₀ : ℝ := -G.entropyS A - G.entropyT A
  have hprod : ∀ c ∈ A,
      (∏ i, (G.marginal A {i} c / G.runArea A i)) = Real.exp (X c) := by
    intro c hc
    dsimp only [X]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Real.exp_sub, Real.exp_log (G.marginal_pos hc {i}), Real.exp_log (G.runArea_pos hA i)]
  have hsum_eq :
      ∑ c ∈ A, G.cellMass c * ∏ i, (G.marginal A {i} c / G.runArea A i) =
        ∑ c ∈ A, G.cellMass c * Real.exp (X c) :=
    Finset.sum_congr rfl (fun c hc => by rw [hprod c hc])
  rw [hsum_eq]
  have hX_avg : ∑ c ∈ A, G.cellMass c * X c = μ₀ := by
    have hX_sub : ∀ c, X c = (∑ i, Real.log (G.marginal A {i} c)) - G.entropyS A := by
      intro c
      simp only [X, Finset.sum_sub_distrib, entropyS]
    simp_rw [hX_sub, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hA, one_mul]
    dsimp only [μ₀]
    unfold entropyT
    ring
  have hpt : ∀ c ∈ A,
      G.cellMass c * (Real.exp μ₀ * ((X c - μ₀) + 1)) ≤ G.cellMass c * Real.exp (X c) := by
    intro c _
    refine mul_le_mul_of_nonneg_left ?_ (G.cellMass_nonneg c)
    calc
      Real.exp μ₀ * ((X c - μ₀) + 1) ≤ Real.exp μ₀ * Real.exp (X c - μ₀) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (X c - μ₀)) (Real.exp_pos μ₀).le
      _ = Real.exp (X c) := by rw [← Real.exp_add, add_sub_cancel]
  calc
    Real.exp (-G.entropyS A - G.entropyT A)
      = Real.exp μ₀ * (μ₀ + 1 * (1 - μ₀)) := by dsimp only [μ₀]; ring
    _ = Real.exp μ₀ * ((∑ c ∈ A, G.cellMass c * X c) + (∑ c ∈ A, G.cellMass c) * (1 - μ₀)) := by
        rw [hX_avg, hA]
    _ = ∑ c ∈ A, G.cellMass c * (Real.exp μ₀ * ((X c - μ₀) + 1)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => by ring)
    _ ≤ ∑ c ∈ A, G.cellMass c * Real.exp (X c) := Finset.sum_le_sum hpt

theorem sum_runWeight_mul_runLength
    {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) (j : Fin n) :
    ∑ c ∈ A, G.runWeight A j c * G.runLength A c j = (G.runArea A j)⁻¹ := by
  have hterm : ∀ c ∈ A, G.runWeight A j c * G.runLength A c j = G.cellMass c / G.runArea A j := by
    intro c hc
    have hL : G.runLength A c j ≠ 0 := (G.runLength_pos hc j).ne'
    unfold runWeight
    rw [div_right_comm, div_mul_cancel₀ _ hL]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hA, one_div]

theorem sum_runWeight_mul_max_sub_one (A : Finset G.Index) (i : Fin n) :
    ∑ c ∈ A, G.runWeight A i c * max (G.runLength A c i - 1) 0 =
      (G.runArea A i)⁻¹ * ∑ c ∈ A, G.cellMass c * max (1 - 1 / G.runLength A c i) 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  have hLpos : 0 < G.runLength A c i := G.runLength_pos hc i
  have hLne : G.runLength A c i ≠ 0 := hLpos.ne'
  have hmax : max (G.runLength A c i - 1) 0 =
      G.runLength A c i * max (1 - 1 / G.runLength A c i) 0 := by
    rw [mul_max_of_nonneg _ _ hLpos.le, mul_zero, mul_sub, mul_one, mul_one_div_cancel hLne]
  unfold runWeight
  rw [hmax, ← mul_assoc, div_right_comm, div_mul_cancel₀ _ hLne]
  ring

theorem prod_inv_runArea_eq_exp_neg_entropyS
    {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) :
    (∏ j, (G.runArea A j)⁻¹) = Real.exp (-G.entropyS A) := by
  unfold entropyS
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Real.exp_neg, Real.exp_log (G.runArea_pos hA j)]

theorem sum_tupleWeight_mul_boxCut
    {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) :
    ∑ C ∈ Fintype.piFinset (fun _ : Fin n => A), G.tupleWeight A C * G.boxCut A C =
      Real.exp (-G.entropyS A) * G.excess A := by
  unfold boxCut
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold excess
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let g : Fin n → G.Index → ℝ := fun j c =>
    G.runWeight A j c * if j = i then max (G.runLength A c j - 1) 0 else G.runLength A c j
  have hterm : ∀ C : Fin n → G.Index,
      G.tupleWeight A C *
        (max (G.runLength A (C i) i - 1) 0 *
          ∏ j ∈ Finset.univ.erase i, G.runLength A (C j) j) =
        ∏ j, g j (C j) := by
    intro C
    dsimp only [g]
    rw [Finset.prod_mul_distrib]
    unfold tupleWeight
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  simp_rw [hterm]
  rw [Finset.sum_prod_piFinset A g,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : ∑ c ∈ A, g i c =
      (G.runArea A i)⁻¹ * ∑ c ∈ A, G.cellMass c * max (1 - 1 / G.runLength A c i) 0 := by
    dsimp only [g]
    simp only [↓reduceIte]
    exact G.sum_runWeight_mul_max_sub_one A i
  have hj : ∏ j ∈ Finset.univ.erase i, ∑ c ∈ A, g j c =
      ∏ j ∈ Finset.univ.erase i, (G.runArea A j)⁻¹ := by
    refine Finset.prod_congr rfl (fun j hj_mem => ?_)
    dsimp only [g]
    simp only [Finset.ne_of_mem_erase hj_mem, ↓reduceIte]
    exact G.sum_runWeight_mul_runLength hA j
  rw [hi, hj, mul_right_comm,
    Finset.mul_prod_erase Finset.univ (fun j => (G.runArea A j)⁻¹) (Finset.mem_univ i),
    G.prod_inv_runArea_eq_exp_neg_entropyS hA]

/-- Choosing one run in every direction at random, as in the proof of Lemma 3,
some choice `C` satisfies `|E ∩ B_C| - ∑ (|C_i| - 1)_+ ∏_{j ≠ i} |C_j| ≥ e^{-S-T} - e^{-S} w`. -/
theorem exists_runs_overlap (A : Finset G.Index) (hA : ∑ c ∈ A, G.cellMass c = 1) :
    ∃ C : Fin n → G.Index, (∀ i, C i ∈ A) ∧
      Real.exp (-G.entropyS A - G.entropyT A) - Real.exp (-G.entropyS A) * G.excess A ≤
        G.boxMass A C - G.boxCut A C := by
  let Ω := Fintype.piFinset (fun _ : Fin n => A)
  let val := Real.exp (-G.entropyS A - G.entropyT A) - Real.exp (-G.entropyS A) * G.excess A
  have hsum_wt : ∑ C ∈ Ω, G.tupleWeight A C = 1 := G.sum_tupleWeight hA
  have hΩ_ne : Ω.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum_wt
    norm_num at hsum_wt
  have havg : ∑ C ∈ Ω, G.tupleWeight A C * val ≤
      ∑ C ∈ Ω, G.tupleWeight A C * (G.boxMass A C - G.boxCut A C) := by
    rw [← Finset.sum_mul, hsum_wt, one_mul]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, G.sum_tupleWeight_mul_boxCut hA]
    exact sub_le_sub_right (G.exp_neg_entropyS_sub_entropyT_le_sum_boxMass hA) _
  obtain ⟨C, hCΩ, hle⟩ := Finset.exists_le_of_sum_le hΩ_ne havg
  have hCA : ∀ i, C i ∈ A := Fintype.mem_piFinset.mp hCΩ
  refine ⟨C, hCA, ?_⟩
  exact le_of_mul_le_mul_left hle (G.tupleWeight_pos hA hCA)

end RectangularGrid

end CubeWulffV2
