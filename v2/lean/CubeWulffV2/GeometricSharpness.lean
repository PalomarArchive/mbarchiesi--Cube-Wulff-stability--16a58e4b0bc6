module

public import CubeWulffV2.BoxPerimeter
public import CubeWulffV2.Sharpness
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The bipartite family of actual boxes and the sharpness assertions of
Theorem 1 in all dimensions `n ≥ 2` (even and odd). -/

namespace CubeWulffV2

open MeasureTheory Finset

noncomputable def bipartiteLengths (p q : ℕ) (a b : ℝ) : Fin (p + q) → ℝ :=
  Fin.append (fun _ => Real.exp a) (fun _ => Real.exp b)

theorem bipartiteLengths_pos (p q : ℕ) (a b : ℝ) :
    ∀ i, 0 < bipartiteLengths p q a b i := by
  intro i
  refine Fin.addCases (motive := fun i => 0 < bipartiteLengths p q a b i) ?_ ?_ i
  · intro j
    simpa only [bipartiteLengths, Fin.append_left] using Real.exp_pos a
  · intro j
    simpa only [bipartiteLengths, Fin.append_right] using Real.exp_pos b

theorem bipartiteLengths_prod (p q : ℕ) (a b : ℝ)
    (hsum : (p : ℝ) * a + (q : ℝ) * b = 0) :
    ∏ i : Fin (p + q), bipartiteLengths p q a b i = 1 := by
  rw [Fin.prod_univ_add]
  simp only [bipartiteLengths, Fin.append_left, Fin.append_right]
  simp only [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
  rw [← Real.exp_add, hsum, Real.exp_zero]

theorem volume_bipartiteBox (p q : ℕ) (a b : ℝ)
    (hsum : (p : ℝ) * a + (q : ℝ) * b = 0) :
    volume (centeredBox (p + q) (bipartiteLengths p q a b)) = 1 := by
  rw [volume_centeredBox]
  rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
    (f := bipartiteLengths p q a b) (fun i _ => (bipartiteLengths_pos p q a b i).le)]
  rw [bipartiteLengths_prod p q a b hsum]
  norm_num

theorem bipartiteLengths_overlap_pos (p q : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 0) :
    (∏ i : Fin (p + q), min (bipartiteLengths p q a b i) 1) =
      Real.exp ((q : ℝ) * b) := by
  have hlarge : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr ha
  have hsmall : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
  rw [Fin.prod_univ_add]
  simp only [bipartiteLengths, Fin.append_left, Fin.append_right]
  simp only [min_eq_right hlarge, min_eq_left hsmall,
    Finset.prod_const, Finset.card_fin, one_pow, one_mul]
  rw [← Real.exp_nat_mul]

theorem bipartiteLengths_overlap_neg (p q : ℕ) (a b : ℝ)
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∏ i : Fin (p + q), min (bipartiteLengths p q a b i) 1) =
      Real.exp ((p : ℝ) * a) := by
  have hsmall : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
  have hlarge : 1 ≤ Real.exp b := Real.one_le_exp_iff.mpr hb
  rw [Fin.prod_univ_add]
  simp only [bipartiteLengths, Fin.append_left, Fin.append_right]
  simp only [min_eq_left hsmall, min_eq_right hlarge,
    Finset.prod_const, Finset.card_fin, one_pow, mul_one]
  rw [← Real.exp_nat_mul]

theorem bipartiteLengths_sum_inv (p q : ℕ) (a b : ℝ) :
    (∑ i : Fin (p + q), (bipartiteLengths p q a b i)⁻¹) =
      (p : ℝ) * Real.exp (-a) + (q : ℝ) * Real.exp (-b) := by
  rw [Fin.sum_univ_add]
  simp only [bipartiteLengths, Fin.append_left, Fin.append_right]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Real.exp_neg]

noncomputable def bipartiteBoxPos (p q : ℕ) (ε : ℝ) : Set (Space (p + q)) :=
  centeredBox (p + q) (bipartiteLengths p q ((q : ℝ) * ε) (-((p : ℝ) * ε)))

noncomputable def bipartiteBoxNeg (p q : ℕ) (ε : ℝ) : Set (Space (p + q)) :=
  centeredBox (p + q) (bipartiteLengths p q (-((q : ℝ) * ε)) ((p : ℝ) * ε))

theorem volume_bipartiteBoxPos (p q : ℕ) (ε : ℝ) :
    volume (bipartiteBoxPos p q ε) = 1 :=
  volume_bipartiteBox p q ((q : ℝ) * ε) (-((p : ℝ) * ε)) (by ring)

theorem volume_bipartiteBoxNeg (p q : ℕ) (ε : ℝ) :
    volume (bipartiteBoxNeg p q ε) = 1 :=
  volume_bipartiteBox p q (-((q : ℝ) * ε)) ((p : ℝ) * ε) (by ring)

theorem alpha_bipartiteBoxPos (p q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    alpha (p + q) (bipartiteBoxPos p q ε) = bipartiteBoxAsymmetry p q ε := by
  unfold bipartiteBoxPos
  rw [alpha_centeredBox (p + q) _ (bipartiteLengths_pos p q _ _)
    (volume_bipartiteBoxPos p q ε)]
  rw [bipartiteLengths_overlap_pos p q _ _ (by positivity)
    (neg_nonpos.mpr (by positivity))]
  unfold bipartiteBoxAsymmetry
  congr 2
  congr 1
  ring

theorem alpha_bipartiteBoxNeg (p q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    alpha (p + q) (bipartiteBoxNeg p q ε) = bipartiteBoxAsymmetry p q ε := by
  unfold bipartiteBoxNeg
  rw [alpha_centeredBox (p + q) _ (bipartiteLengths_pos p q _ _)
    (volume_bipartiteBoxNeg p q ε)]
  rw [bipartiteLengths_overlap_neg p q _ _
    (neg_nonpos.mpr (by positivity)) (by positivity)]
  unfold bipartiteBoxAsymmetry
  congr 2
  congr 1
  ring

theorem deficit_bipartiteBoxPos_le (p q : ℕ) (hp : 0 < p) (ε : ℝ) :
    deficit (bipartiteBoxPos p q ε) ≤ bipartiteBoxDeficitPos p q ε := by
  have hbound := perimeter_centeredBox_le_sum_inv_of_pos (p + q)
    (by omega) (bipartiteLengths p q ((q : ℝ) * ε) (-((p : ℝ) * ε)))
    (bipartiteLengths_pos p q _ _) (bipartiteLengths_prod p q _ _ (by ring))
  rw [bipartiteLengths_sum_inv, neg_neg] at hbound
  unfold deficit bipartiteBoxPos bipartiteBoxDeficitPos
  push_cast at *
  linarith

theorem deficit_bipartiteBoxNeg_le (p q : ℕ) (hp : 0 < p) (ε : ℝ) :
    deficit (bipartiteBoxNeg p q ε) ≤ bipartiteBoxDeficitNeg p q ε := by
  have hbound := perimeter_centeredBox_le_sum_inv_of_pos (p + q)
    (by omega) (bipartiteLengths p q (-((q : ℝ) * ε)) ((p : ℝ) * ε))
    (bipartiteLengths_pos p q _ _) (bipartiteLengths_prod p q _ _ (by ring))
  rw [bipartiteLengths_sum_inv, neg_neg] at hbound
  unfold deficit bipartiteBoxNeg bipartiteBoxDeficitNeg
  push_cast at *
  linarith

/-- Sharpness bound for any bipartite dimension split `n = p + q` with
`p, q > 0`, witnessed by actual centered boxes. -/
theorem bipartite_sharpness (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c : ℝ)
    (hall : ∀ E : Set (Space (p + q)), HasFinitePerimeter E → volume E = 1 →
      c * alpha (p + q) E ^ 2 ≤ deficit E) :
    c ≤ ((p : ℝ) + (q : ℝ)) / (8 * (p : ℝ) * (q : ℝ)) := by
  apply bipartite_box_coefficient_le p q hp hq c
  intro ε hε
  have hpos := hall (bipartiteBoxPos p q ε)
    (hasFinitePerimeter_centeredBox_of_pos (p + q) (by omega) _
      (bipartiteLengths_pos p q _ _))
    (volume_bipartiteBoxPos p q ε)
  rw [alpha_bipartiteBoxPos p q ε hε] at hpos
  have hpos' := hpos.trans (deficit_bipartiteBoxPos_le p q hp ε)
  have hneg := hall (bipartiteBoxNeg p q ε)
    (hasFinitePerimeter_centeredBox_of_pos (p + q) (by omega) _
      (bipartiteLengths_pos p q _ _))
    (volume_bipartiteBoxNeg p q ε)
  rw [alpha_bipartiteBoxNeg p q ε hε] at hneg
  have hneg' := hneg.trans (deficit_bipartiteBoxNeg_le p q hp ε)
  have havg := bipartiteBoxDeficit_eq_avg p q ε
  linarith

private theorem exists_bipartite_split (n : ℕ) (hn : 2 ≤ n) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p * q = n ^ 2 / 4 ∧ n = p + q := by
  let k := n / 2
  have hsplit : n = k + k ∨ n = k + (k + 1) := by omega
  rcases hsplit with h | h
  · refine ⟨k, k, by omega, by omega, ?_, h⟩
    let t := k * k
    have hsq : n ^ 2 = 4 * t := by rw [h]; ring
    omega
  · refine ⟨k, k + 1, by omega, by omega, ?_, h⟩
    let t := k * (k + 1)
    have hsq : n ^ 2 = 4 * t + 1 := by rw [h]; ring
    omega

/-- In every dimension `n ≥ 2`, any admissible stability constant is at most
`n / (8 ⌊n²/4⌋)`. -/
theorem mainSharpness_floor (n : ℕ) (hn : 2 ≤ n) (c : ℝ)
    (hall : ∀ E : Set (Space n), HasFinitePerimeter E → volume E = 1 →
      c * alpha n E ^ 2 ≤ deficit E) :
    c ≤ (n : ℝ) / (8 * ((n ^ 2 / 4 : ℕ) : ℝ)) := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := exists_bipartite_split n hn
  have hbound := bipartite_sharpness p q hp hq c hall
  have heq : (((p + q : ℕ) : ℝ) / (8 * (((p + q) ^ 2 / 4 : ℕ) : ℝ))) =
      ((p : ℝ) + (q : ℝ)) / (8 * (p : ℝ) * (q : ℝ)) := by
    rw [← hpq]
    push_cast
    ring
  rwa [heq]

/-- Even-dimensional specialization of `mainSharpness_floor`: `c ≤ 1 / (2n)`. -/
theorem mainSharpness_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (c : ℝ)
    (hall : ∀ E : Set (Space n), HasFinitePerimeter E → volume E = 1 →
      c * alpha n E ^ 2 ≤ deficit E) :
    c ≤ 1 / (2 * (n : ℝ)) := by
  have hfloor := mainSharpness_floor n hn c hall
  rcases heven with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (m : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hdiv : (m + m) ^ 2 / 4 = m * m := by
    let t := m * m
    have hsq : (m + m) ^ 2 = 4 * t := by ring
    omega
  have heq : ((m + m : ℕ) : ℝ) / (8 * (((m + m) ^ 2 / 4 : ℕ) : ℝ)) =
      1 / (2 * ((m + m : ℕ) : ℝ)) := by
    rw [hdiv]
    push_cast
    field_simp [hmR.ne', hm2]
    ring
  rwa [heq] at hfloor

/-- Odd-dimensional specialization of `mainSharpness_floor`:
`c ≤ n / (2(n² - 1))`. -/
theorem mainSharpness_odd (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) (c : ℝ)
    (hall : ∀ E : Set (Space n), HasFinitePerimeter E → volume E = 1 →
      c * alpha n E ^ 2 ≤ deficit E) :
    c ≤ (n : ℝ) / (2 * ((n : ℝ) ^ 2 - 1)) := by
  have hfloor := mainSharpness_floor n hn c hall
  rcases hodd with ⟨k, rfl⟩
  have hdiv : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
    let t := k * (k + 1)
    have hsq : (2 * k + 1) ^ 2 = 4 * t + 1 := by ring
    omega
  have heq : ((2 * k + 1 : ℕ) : ℝ) / (8 * (((2 * k + 1) ^ 2 / 4 : ℕ) : ℝ)) =
      ((2 * k + 1 : ℕ) : ℝ) / (2 * (((2 * k + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    rw [hdiv]
    congr 1
    push_cast
    ring
  rwa [heq] at hfloor

/-- The complete sharpness assertion of Theorem 1, witnessed by actual centered
boxes in all dimensions `n ≥ 2`. -/
theorem mainSharpness : MainSharpness := by
  intro n hn c hall
  exact ⟨mainSharpness_floor n hn c hall,
    fun heven => mainSharpness_even n hn heven c hall,
    fun hodd => mainSharpness_odd n hn hodd c hall⟩

end CubeWulffV2
