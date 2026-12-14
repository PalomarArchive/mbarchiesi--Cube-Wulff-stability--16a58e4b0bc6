module

public import CubeWulffV2.GridFaceCoarea
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

/-! The dual distributional perimeter of a finite union of grid cells is
bounded by half the total area of its exposed faces. -/

namespace CubeWulffV2.RectangularGrid

open MeasureTheory Set
open scoped ENNReal

variable {m : ℕ} (G : RectangularGrid (m + 1))

private def faceBase (a : G.Index) (i : Fin (m + 1)) : Set (Space m) :=
  Set.Icc (G.lower a ∘ i.succAbove) (G.upper a ∘ i.succAbove)

/-- Signed flux through a section of a cell at coordinate `s`. -/
private noncomputable def flux (a : G.Index) (i : Fin (m + 1))
    (φ : PerimeterTest (m + 1)) (s : ℝ) : ℝ :=
  ∫ y in G.faceBase a i, φ.val (i.insertNth s y)

private theorem flux_bound (a : G.Index) (i : Fin (m + 1)) (φ : PerimeterTest (m + 1))
    (s : ℝ) : |G.flux a i φ s| ≤ G.faceArea a i := by
  have hmass : (volume (G.faceBase a i)).toReal = ∏ j, G.width a (i.succAbove j) := by
    rw [faceBase, Real.volume_Icc_pi, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact ENNReal.toReal_ofReal (G.width_pos a _).le
  have harea : (∏ j, G.width a (i.succAbove j)) = G.faceArea a i := by
    apply mul_left_cancel₀ (G.width_pos a i).ne'
    rw [← Fin.prod_univ_succAbove (G.width a) i, faceArea, mul_comm,
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := G.faceBase a i)
    (f := fun y => φ.val (i.insertNth s y)) (C := 1) isCompact_Icc.measure_lt_top
    (fun y _ => by simpa [Real.norm_eq_abs] using φ.property.2.2 (i.insertNth s y))
  simpa [flux, Real.norm_eq_abs, Measure.real, hmass, harea] using h

private theorem cell_flux (a : G.Index) (i : Fin (m + 1)) (φ : PerimeterTest (m + 1)) :
    (∫ x in G.cell a, (fderiv ℝ φ.val x) (Pi.single i 1)) =
      G.flux a i φ (G.upper a i) - G.flux a i φ (G.lower a i) := by
  classical
  let f : Fin (m + 1) → Space (m + 1) → ℝ := fun j x => if j = i then φ.val x else 0
  let f' : Fin (m + 1) → Space (m + 1) → Space (m + 1) →L[ℝ] ℝ :=
    fun j x => if j = i then fderiv ℝ φ.val x else 0
  have hc (j) : Continuous (f j) := by
    by_cases hji : j = i
    · simpa [f, hji] using φ.property.1.continuous
    · simpa [f, hji] using (continuous_const (y := (0 : ℝ)) (X := Space (m + 1)))
  have hd (x : Space (m + 1)) (j) : HasFDerivAt (f j) (f' j x) x := by
    by_cases hji : j = i
    · simpa [f, f', hji] using ((φ.property.1.differentiable (by simp)) x).hasFDerivAt
    · simpa [f, f', hji] using (hasFDerivAt_const (x := x) (0 : ℝ))
  have hsum (x) : (∑ j, (f' j x) (Pi.single j 1)) = (fderiv ℝ φ.val x) (Pi.single i 1) := by
    rw [Finset.sum_eq_single i] <;> simp_all [f']
  have hcont : Continuous (fun x => (fderiv ℝ φ.val x) (Pi.single i 1)) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable'
    (G.lower a) (G.upper a) (fun j => (G.lower_lt_upper a j).le)
    f f' ∅ (by simp) (fun j => (hc j).continuousOn) (fun x _ j => hd x j)
    (by simp_rw [hsum]; exact hcont.continuousOn.integrableOn_compact isCompact_Icc)
  have hae : G.cell a =ᵐ[volume] Set.Icc (G.lower a) (G.upper a) := by
    rw [cell, volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  rw [setIntegral_congr_set hae]
  simp_rw [hsum] at hdiv
  rw [hdiv, Finset.sum_eq_single i]
  · simp [f, flux, faceBase]
  · intro j _ hji
    simp [f, hji]
  · simp

private theorem shared_flux {a b : G.Index} {i : Fin (m + 1)} (hab : G.Next a b i)
    (φ : PerimeterTest (m + 1)) : G.flux a i φ (G.upper a i) = G.flux b i φ (G.lower b i) := by
  have hcut : G.upper a i = G.lower b i := congrArg (G.cut i) (Fin.ext hab.1)
  have hbase : G.faceBase a i = G.faceBase b i := by
    unfold faceBase
    congr 1 <;> funext j <;> simp [lower, upper, hab.2 _ (Fin.succAbove_ne _ _)]
  rw [flux, flux, hcut, hbase]

private theorem sum_unique_neighbor {ι : Type*} (A : Finset ι) (p : ι → Prop)
    [DecidablePred p] (hu : ∀ b c, p b → p c → b = c) (k : ℝ)
    [Decidable (∃ b ∈ A, p b)] :
    (∑ b ∈ A, if p b then k else 0) = if ∃ b ∈ A, p b then k else 0 := by
  classical
  by_cases h : ∃ b ∈ A, p b
  · obtain ⟨b, hb, hp⟩ := h
    rw [ite_eq_left ⟨b, hb, hp⟩, Finset.sum_eq_single_of_mem b hb]
    · simp [hp]
    · intro c _ hcb
      exact ite_eq_right (fun hc => hcb (hu c b hc hp))
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun b hb => ite_eq_right (fun hp => h ⟨b, hb, hp⟩)

open scoped Classical in
/-- The sum of the outgoing flux through internal faces equals the incoming
flux through exactly the same faces. -/
private theorem internal_flux (A : Finset G.Index) (i : Fin (m + 1))
    (φ : PerimeterTest (m + 1)) :
    (∑ a ∈ A, if ∃ b ∈ A, G.Next a b i then G.flux a i φ (G.upper a i) else 0) =
    ∑ b ∈ A, if ∃ a ∈ A, G.Next a b i then G.flux b i φ (G.lower b i) else 0 := by
  classical
  let R (a b : G.Index) := G.Next a b i
  let F (a : G.Index) := G.flux a i φ (G.upper a i)
  let L (a : G.Index) := G.flux a i φ (G.lower a i)
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, if R a b then F a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact (sum_unique_neighbor A (R a) (fun _ _ => G.next_right_unique) (F a)).symm
    _ = ∑ a ∈ A, ∑ b ∈ A, if R a b then L b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs with h
      · exact G.shared_flux h φ
      · rfl
    _ = ∑ b ∈ A, ∑ a ∈ A, if R a b then L b else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      exact sum_unique_neighbor A (fun a => R a b) (fun _ _ => G.next_left_unique) (L b)

/-- Total exposed area of the two faces of a cell orthogonal to one coordinate. -/
noncomputable def exposedArea {n : ℕ} (H : RectangularGrid n) (A : Finset H.Index)
    (i : Fin n) (a : H.Index) : ℝ := by
  classical
  exact H.faceArea a i *
    ((if ∃ b ∈ A, H.Next a b i then 0 else 1) +
     (if ∃ b ∈ A, H.Next b a i then 0 else 1))

theorem exposedArea_nonneg {n : ℕ} (H : RectangularGrid n) (A : Finset H.Index)
    (i : Fin n) (a : H.Index) : 0 ≤ H.exposedArea A i a := by
  classical
  unfold exposedArea
  exact mul_nonneg (H.faceArea_nonneg a i) (by split_ifs <;> norm_num)

private theorem testIntegral_le_exposed (A : Finset G.Index) (i : Fin (m + 1))
    (φ : PerimeterTest (m + 1)) :
    |∫ x in G.realize A, (fderiv ℝ φ.val x) (Pi.single i 1)| ≤ ∑ a ∈ A, G.exposedArea A i a := by
  classical
  let F (a : G.Index) := G.flux a i φ (G.upper a i)
  let L (a : G.Index) := G.flux a i φ (G.lower a i)
  let hasR (a : G.Index) := ∃ b ∈ A, G.Next a b i
  let hasL (a : G.Index) := ∃ b ∈ A, G.Next b a i
  let X (a : G.Index) := (if hasR a then 0 else F a) - (if hasL a then 0 else L a)
  have hcancel := G.internal_flux A i φ
  change (∑ a ∈ A, if hasR a then F a else 0) =
    ∑ a ∈ A, if hasL a then L a else 0 at hcancel
  have hdecomp (a : G.Index) :
      F a - L a = X a + (if hasR a then F a else 0) - (if hasL a then L a else 0) := by
    dsimp [X]
    split_ifs <;> ring
  have hcont : Continuous (fun x => (fderiv ℝ φ.val x) (Pi.single i 1)) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hflux : (∫ x in G.realize A, (fderiv ℝ φ.val x) (Pi.single i 1)) =
      ∑ a ∈ A, X a := by
    rw [realize, integral_biUnion_finset A (fun a _ => G.measurableSet_cell a)
      (fun _ _ _ _ h => G.cells_disjoint h)]
    · simp_rw [G.cell_flux]
      change (∑ a ∈ A, (F a - L a)) = _
      simp_rw [hdecomp]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hcancel]
      ring
    · intro a _
      apply (hcont.continuousOn.integrableOn_compact (K := Set.Icc (G.lower a) (G.upper a))
        isCompact_Icc).mono_set
      exact fun x hx => ⟨fun j => (hx j (Set.mem_univ j)).1.le,
        fun j => (hx j (Set.mem_univ j)).2.le⟩
  rw [hflux]
  apply (Finset.abs_sum_le_sum_abs X A).trans
  apply Finset.sum_le_sum
  intro a _
  have hf := G.flux_bound a i φ (G.upper a i)
  have hl := G.flux_bound a i φ (G.lower a i)
  change |F a| ≤ _ at hf
  change |L a| ≤ _ at hl
  change |(if hasR a then 0 else F a) - (if hasL a then 0 else L a)| ≤
    G.faceArea a i * ((if hasR a then 0 else 1) + (if hasL a then 0 else 1))
  have htriangle : |F a - L a| ≤ G.faceArea a i * (1 + 1) := by
    have ht := abs_add_le (F a) (-L a)
    rw [abs_neg, ← sub_eq_add_neg] at ht
    linarith
  by_cases hr : hasR a <;> by_cases hb : hasL a
  · simp [hr, hb]
  · simpa [hr, hb] using hl
  · simpa [hr, hb] using hf
  · simpa only [hr, hb, ite_false] using htriangle

theorem directionalVariation_realize_le_exposedArea {n : ℕ} (H : RectangularGrid n)
    (A : Finset H.Index) (i : Fin n) : directionalVariation (H.realize A) i ≤
    ENNReal.ofReal (∑ a ∈ A, H.exposedArea A i a) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    apply iSup_le
    exact fun φ => ENNReal.ofReal_le_ofReal (H.testIntegral_le_exposed A i φ)

/-- The distributional cube perimeter is bounded by the geometric exposed-face
perimeter for every finite rectangular grid. -/
theorem perimeterENN_realize_le_facePerimeter {n : ℕ} (H : RectangularGrid n)
    (A : Finset H.Index) : perimeterENN (H.realize A) ≤ ENNReal.ofReal (H.facePerimeter A) := by
  classical
  unfold perimeterENN facePerimeter
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  apply ENNReal.div_le_div_right _ 2
  rw [Finset.sum_comm]
  change _ ≤ ENNReal.ofReal (∑ i : Fin n, ∑ a ∈ A, H.exposedArea A i a)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => H.exposedArea_nonneg A i a))]
  exact Finset.sum_le_sum fun i _ => H.directionalVariation_realize_le_exposedArea A i

theorem hasFinitePerimeter_realize {n : ℕ} (H : RectangularGrid n) (A : Finset H.Index) :
    HasFinitePerimeter (H.realize A) :=
  ⟨(H.measurableSet_realize A).nullMeasurableSet,
    (H.perimeterENN_realize_le_facePerimeter A).trans_lt ENNReal.ofReal_lt_top⟩

end CubeWulffV2.RectangularGrid
