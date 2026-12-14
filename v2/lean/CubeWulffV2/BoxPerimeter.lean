module

public import CubeWulffV2.BoxGeometry
public import CubeWulffV2.Target
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

namespace CubeWulffV2

open MeasureTheory Set Finset
open scoped ENNReal

private theorem box_integral_coordinate (m : ℕ) (ℓ : Fin (m + 1) → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (φ : PerimeterTest (m + 1)) (i : Fin (m + 1)) :
    (∫ x in centeredBox (m + 1) ℓ, (fderiv ℝ φ.val x) (Pi.single i 1)) =
      (∫ y in Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
          ((fun j => ℓ j / 2) ∘ i.succAbove),
          φ.val (i.insertNth (ℓ i / 2) y)) -
      (∫ y in Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
          ((fun j => ℓ j / 2) ∘ i.succAbove),
          φ.val (i.insertNth (-(ℓ i / 2)) y)) := by
  let a : Space (m + 1) := fun j => -(ℓ j / 2)
  let b : Space (m + 1) := fun j => ℓ j / 2
  have hab : a ≤ b := fun j => by dsimp [a, b]; linarith [hℓ j]
  let f : Fin (m + 1) → Space (m + 1) → ℝ :=
    fun j x => if j = i then φ.val x else 0
  let f' : Fin (m + 1) → Space (m + 1) → Space (m + 1) →L[ℝ] ℝ :=
    fun j x => if j = i then fderiv ℝ φ.val x else 0
  have hc : ∀ j, ContinuousOn (f j) (Set.Icc a b) := by
    intro j
    by_cases hji : j = i
    · simpa [f, hji] using φ.property.1.continuous.continuousOn
    · simpa [f, hji] using
        (continuous_const.continuousOn : ContinuousOn (fun _ : Space (m + 1) => (0 : ℝ))
          (Set.Icc a b))
  have hd : ∀ x ∈ (Set.univ.pi fun j => Set.Ioo (a j) (b j)) \ (∅ : Set (Space (m + 1))),
      ∀ j, HasFDerivAt (f j) (f' j x) x := by
    intro x _ j
    by_cases hji : j = i
    · simpa [f, f', hji] using
        ((φ.property.1.differentiable (by simp)) x).hasFDerivAt
    · simpa [f, f', hji] using (hasFDerivAt_const (x := x) (0 : ℝ))
  have hcd : Continuous (fun x : Space (m + 1) =>
      (fderiv ℝ φ.val x) (Pi.single i 1)) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply
      continuous_const
  have hsum (x : Space (m + 1)) :
      (∑ j, (f' j x) (Pi.single j 1)) =
        (fderiv ℝ φ.val x) (Pi.single i 1) := by
    classical
    calc
      _ = (f' i x) (Pi.single i 1) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          simp [f', hji]
        · simp
      _ = _ := by simp [f']
  have hi : IntegrableOn (fun x => ∑ j, (f' j x) (Pi.single j 1)) (Set.Icc a b) := by
    have hi' := hcd.continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc : IsCompact (Set.Icc a b))
    simpa only [hsum] using hi'
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable'
    a b hab f f' ∅ (by simp) hc hd hi
  have hae : centeredBox (m + 1) ℓ =ᵐ[volume] Set.Icc a b := by
    rw [centeredBox_eq_pi]
    change (Set.univ.pi fun j => Set.Ioo (a j) (b j)) =ᵐ[volume] Set.Icc a b
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  rw [setIntegral_congr_set hae]
  simp_rw [hsum] at hdiv
  have hfront :
      (∑ j : Fin (m + 1),
        ∫ y in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          f j (j.insertNth (b j) y)) =
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        φ.val (i.insertNth (b i) y) := by
    classical
    calc
      _ = ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          f i (i.insertNth (b i) y) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          simp [f, hji]
        · simp
      _ = _ := by simp [f]
  have hback :
      (∑ j : Fin (m + 1),
        ∫ y in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          f j (j.insertNth (a j) y)) =
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        φ.val (i.insertNth (a i) y) := by
    classical
    calc
      _ = ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          f i (i.insertNth (a i) y) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          simp [f, hji]
        · simp
      _ = _ := by simp [f]
  rw [Finset.sum_sub_distrib, hfront, hback] at hdiv
  simpa [a, b] using hdiv

private theorem box_integral_coordinate_bound (m : ℕ) (ℓ : Fin (m + 1) → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (φ : PerimeterTest (m + 1)) (i : Fin (m + 1)) :
    |∫ x in centeredBox (m + 1) ℓ,
        (fderiv ℝ φ.val x) (Pi.single i 1)| ≤
      2 * (volume
        (Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
          ((fun j => ℓ j / 2) ∘ i.succAbove))).toReal := by
  let F : Set (Space m) :=
    Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
      ((fun j => ℓ j / 2) ∘ i.succAbove)
  have hF : volume F < ⊤ := isCompact_Icc.measure_lt_top
  have hfront :
      |∫ y in F, φ.val (i.insertNth (ℓ i / 2) y)| ≤ (volume F).toReal := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := F)
      (f := fun y => φ.val (i.insertNth (ℓ i / 2) y))
      (C := 1) hF (fun y _ => by
        simpa [Real.norm_eq_abs] using φ.property.2.2 (i.insertNth (ℓ i / 2) y))
    simpa [Real.norm_eq_abs, Measure.real] using h
  have hback :
      |∫ y in F, φ.val (i.insertNth (-(ℓ i / 2)) y)| ≤ (volume F).toReal := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := F)
      (f := fun y => φ.val (i.insertNth (-(ℓ i / 2)) y))
      (C := 1) hF (fun y _ => by
        simpa [Real.norm_eq_abs] using φ.property.2.2 (i.insertNth (-(ℓ i / 2)) y))
    simpa [Real.norm_eq_abs, Measure.real] using h
  rw [box_integral_coordinate m ℓ hℓ φ i]
  change |(∫ y in F, φ.val (i.insertNth (ℓ i / 2) y)) -
    (∫ y in F, φ.val (i.insertNth (-(ℓ i / 2)) y))| ≤ 2 * (volume F).toReal
  have htri := abs_add_le
    (∫ y in F, φ.val (i.insertNth (ℓ i / 2) y))
    (-(∫ y in F, φ.val (i.insertNth (-(ℓ i / 2)) y)))
  simp only [abs_neg, sub_eq_add_neg] at htri ⊢
  linarith

/-- The dual perimeter of a centered box is bounded by the sum of its face
areas. Only this direction of the box formula is needed for sharpness. -/
theorem perimeterENN_centeredBox_le_faceSum (m : ℕ) (ℓ : Fin (m + 1) → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    perimeterENN (centeredBox (m + 1) ℓ) ≤
      ∑ i : Fin (m + 1),
        volume (Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
          ((fun j => ℓ j / 2) ∘ i.succAbove)) := by
  let face : Fin (m + 1) → Set (Space m) := fun i =>
    Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
      ((fun j => ℓ j / 2) ∘ i.succAbove)
  have hdir (i : Fin (m + 1)) :
      directionalVariation (centeredBox (m + 1) ℓ) i ≤ 2 * volume (face i) := by
    have hface : volume (face i) ≠ ⊤ := (isCompact_Icc.measure_lt_top).ne
    unfold directionalVariation
    apply iSup_le
    intro φ
    calc
      ENNReal.ofReal |∫ x in centeredBox (m + 1) ℓ,
        (fderiv ℝ φ.val x) (Pi.single i 1)| ≤
          ENNReal.ofReal (2 * (volume (face i)).toReal) :=
        ENNReal.ofReal_le_ofReal (box_integral_coordinate_bound m ℓ hℓ φ i)
      _ = 2 * volume (face i) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_toReal hface]
        norm_num
  have hsum :
      (∑ i : Fin (m + 1), directionalVariation (centeredBox (m + 1) ℓ) i) ≤
        ∑ i : Fin (m + 1), 2 * volume (face i) :=
    Finset.sum_le_sum (fun i _ => hdir i)
  unfold perimeterENN
  calc
    (∑ i : Fin (m + 1), directionalVariation (centeredBox (m + 1) ℓ) i) / 2 ≤
        (∑ i : Fin (m + 1), 2 * volume (face i)) / 2 :=
      ENNReal.div_le_div_right hsum 2
    _ = ∑ i : Fin (m + 1), volume (face i) := by
      rw [← Finset.mul_sum, mul_comm]
      exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)

theorem hasFinitePerimeter_centeredBox (m : ℕ) (ℓ : Fin (m + 1) → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    HasFinitePerimeter (centeredBox (m + 1) ℓ) := by
  constructor
  · exact (measurableSet_centeredBox (m + 1) ℓ).nullMeasurableSet
  · have h := perimeterENN_centeredBox_le_faceSum m ℓ hℓ
    have hfinite : (∑ i : Fin (m + 1),
        volume (Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
          ((fun j => ℓ j / 2) ∘ i.succAbove))) < ⊤ := by
      rw [ENNReal.sum_lt_top]
      intro i _
      exact isCompact_Icc.measure_lt_top
    exact lt_of_le_of_lt h hfinite

theorem faceVolume_centeredBox (m : ℕ) (ℓ : Fin (m + 1) → ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (i : Fin (m + 1)) :
    (volume (Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
      ((fun j => ℓ j / 2) ∘ i.succAbove))).toReal =
      ∏ j : Fin m, ℓ (i.succAbove j) := by
  rw [Real.volume_Icc_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  have hlen : ℓ (i.succAbove j) / 2 - -(ℓ (i.succAbove j) / 2) =
      ℓ (i.succAbove j) := by ring
  simp [hlen, hℓ (i.succAbove j)]

theorem perimeter_centeredBox_le_sum_inv (m : ℕ) (ℓ : Fin (m + 1) → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (hprod : ∏ i, ℓ i = 1) :
    perimeter (centeredBox (m + 1) ℓ) ≤ ∑ i, (ℓ i)⁻¹ := by
  have hbound := perimeterENN_centeredBox_le_faceSum m ℓ hℓ
  have hfin : (∑ i : Fin (m + 1),
      volume (Set.Icc ((fun j => -(ℓ j / 2)) ∘ i.succAbove)
        ((fun j => ℓ j / 2) ∘ i.succAbove))) ≠ ⊤ := by
    rw [ne_eq, ENNReal.sum_eq_top]
    push Not
    intro i _
    exact (isCompact_Icc.measure_lt_top).ne
  have hreal := ENNReal.toReal_mono hfin hbound
  unfold perimeter
  rw [ENNReal.toReal_sum (fun i _ => (isCompact_Icc.measure_lt_top).ne)] at hreal
  simp_rw [faceVolume_centeredBox m ℓ (fun i => (hℓ i).le)] at hreal
  have hface (i : Fin (m + 1)) :
      (∏ j : Fin m, ℓ (i.succAbove j)) = (ℓ i)⁻¹ := by
    have hp := Fin.prod_univ_succAbove ℓ i
    rw [hprod] at hp
    exact ((mul_eq_one_iff_inv_eq₀ (ne_of_gt (hℓ i))).mp hp.symm).symm
  simpa only [hface] using hreal

theorem hasFinitePerimeter_centeredBox_of_pos (n : ℕ) (hn : 0 < n)
    (ℓ : Fin n → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    HasFinitePerimeter (centeredBox n ℓ) := by
  cases n with
  | zero => cases hn
  | succ m => exact hasFinitePerimeter_centeredBox m ℓ hℓ

theorem perimeter_centeredBox_le_sum_inv_of_pos (n : ℕ) (hn : 0 < n)
    (ℓ : Fin n → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (hprod : ∏ i, ℓ i = 1) :
    perimeter (centeredBox n ℓ) ≤ ∑ i, (ℓ i)⁻¹ := by
  cases n with
  | zero => cases hn
  | succ m => exact perimeter_centeredBox_le_sum_inv m ℓ hℓ hprod

end CubeWulffV2
