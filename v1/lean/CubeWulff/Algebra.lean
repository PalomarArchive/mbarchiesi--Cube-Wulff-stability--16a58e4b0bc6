module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Algebraic parts of the sectional proof

These are unconditional real inequalities.  Hypotheses involving the geometry of
sections are explicit arguments, not axioms.  In particular this file alone does
not prove the gluing lemma for measurable sets.
-/

namespace CubeWulff

/-- Squaring without multiplying the coefficient of the comparison term.
This is Step 3 of the gluing lemma. -/
theorem square_of_add_error {a b t : ℝ}
    (ha : 0 ≤ a) (ha₂ : a ≤ 2) (_hb : 0 ≤ b) (_hb₂ : b ≤ 2)
    (ht : 0 ≤ t) (hab : a ≤ b + t) :
    a ^ 2 ≤ b ^ 2 + 4 * t := by
  by_cases h : a ≤ b
  · nlinarith [sq_nonneg (a - b)]
  · have h₁ : 0 ≤ a - b := by linarith
    have h₂ : 0 ≤ 4 - (a + b) := by linarith
    nlinarith [mul_nonneg h₁ h₂]

/-- The coefficient-one conclusion, conditional on the *linear* geometric bound. -/
theorem gluing_square {a H V M : ℝ}
    (ha : 0 ≤ a) (ha₂ : a ≤ 2) (hH : 0 ≤ H) (hH₄ : H ≤ 4)
    (hV : 0 ≤ V) (hM : 0 < M)
    (hlinear : a ≤ Real.sqrt H + 18 * V / M) :
    a ^ 2 ≤ H + 72 * V / M := by
  have hs : Real.sqrt H ≤ 2 := by
    nlinarith [Real.sq_sqrt hH, Real.sqrt_nonneg H]
  have h := square_of_add_error ha ha₂ (Real.sqrt_nonneg H) hs
    (show 0 ≤ 18 * V / M by positivity) hlinear
  rw [Real.sq_sqrt hH] at h
  calc
    a ^ 2 ≤ H + 4 * (18 * V / M) := h
    _ = H + 72 * V / M := by ring

/-- A division-free weighted Cauchy--Schwarz estimate. -/
theorem two_error_bound {a b A B d g : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (ha : a ^ 2 ≤ A * d) (hb : b ^ 2 ≤ B * g) :
    (a + b) ^ 2 ≤ (A + B) * (d + g) := by
  have h₁ := mul_nonneg (le_of_lt hB) (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg (le_of_lt hA) (sub_nonneg.mpr hb)
  have hcross : 2 * a * b ≤ A * g + B * d := by
    have hsq := sq_nonneg (B * a - A * b)
    have h₃ := mul_nonneg (le_of_lt hB) h₁
    have h₄ := mul_nonneg (le_of_lt hA) h₂
    have hAB : 0 < A * B := mul_pos hA hB
    have htotal : 0 ≤ (A * B) * (A * g + B * d - 2 * a * b) := by
      nlinarith only [hsq, h₃, h₄]
    have hnonneg := nonneg_of_mul_nonneg_right htotal hAB
    linarith
  nlinarith

/-- Prism transfer with a general inductive constant `K` and aspect-ratio scale `r`.
Here `d` is the lower-dimensional deficit and `g` the scalar aspect-ratio deficit. -/
theorem prism_transfer {a b α K r d g L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hK : 0 < K) (hr : 0 < r) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hbase : a ^ 2 ≤ K * d) (haspect : b ^ 2 ≤ 8 * g)
    (htriangle : α ≤ a + b) (hmargin : K * r + 8 ≤ L) :
    α ^ 2 ≤ L * (d / r + g) := by
  have hbase' : a ^ 2 ≤ (K * r) * (d / r) := by
    have hid : (K * r) * (d / r) = K * d := by
      field_simp
    rwa [hid]
  have hcs := two_error_bound (mul_pos hK hr) (by norm_num : (0 : ℝ) < 8)
    hbase' haspect
  have hdef : 0 ≤ d / r + g := by positivity
  have hm := mul_le_mul_of_nonneg_right hmargin hdef
  have hsq : α ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  exact hsq.trans (hcs.trans hm)

/-- Averaging the prism estimates preserves their constant. -/
theorem average_prism_bound {ι : Type*} (s : Finset ι)
    (μ a d : ι → ℝ) (K : ℝ)
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hp : ∀ j ∈ s, a j ^ 2 ≤ K * d j) :
    (∑ j ∈ s, μ j * a j ^ 2) ≤ K * ∑ j ∈ s, μ j * d j := by
  calc
    (∑ j ∈ s, μ j * a j ^ 2) ≤ ∑ j ∈ s, μ j * (K * d j) := by
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hp j hj) (hμ j hj)
    _ = K * ∑ j ∈ s, μ j * d j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

/-- Finite weighted Cauchy--Schwarz, proved through the variance identity. -/
theorem weighted_square_le {ι : Type*} (s : Finset ι) (μ a : ι → ℝ)
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hmass : ∑ j ∈ s, μ j = 1) :
    (∑ j ∈ s, μ j * a j) ^ 2 ≤ ∑ j ∈ s, μ j * a j ^ 2 := by
  let A := ∑ j ∈ s, μ j * a j
  have hv : 0 ≤ ∑ j ∈ s, μ j * (a j - A) ^ 2 :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hμ j hj) (sq_nonneg _)
  have hid : (∑ j ∈ s, μ j * (a j - A) ^ 2) =
      (∑ j ∈ s, μ j * a j ^ 2) - A ^ 2 := by
    calc
      (∑ j ∈ s, μ j * (a j - A) ^ 2) =
          ∑ j ∈ s, (μ j * a j ^ 2 - (2 * A) * (μ j * a j) + A ^ 2 * μ j) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = (∑ j ∈ s, μ j * a j ^ 2) - A ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hmass]
        change (∑ j ∈ s, μ j * a j ^ 2) - (2 * A) * A + A ^ 2 * 1 = _
        ring
  rw [hid] at hv
  exact sub_nonneg.mp hv

/-- The linear and squared gluing bounds in terms of any positive maximum section mass. -/
theorem gluing_from_anchor_of_pos {ι : Type*} (s : Finset ι) (μ a : ι → ℝ)
    {α anchor V M : ℝ}
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hmass : ∑ j ∈ s, μ j = 1)
    (ha : ∀ j ∈ s, 0 ≤ a j) (ha₂ : ∀ j ∈ s, a j ≤ 2)
    (hα : 0 ≤ α) (hα₂ : α ≤ 2) (hV : 0 ≤ V) (hM : 0 < M)
    (hnear : α ≤ anchor + 16 * V / M)
    (hcompare : anchor ≤ (∑ j ∈ s, μ j * a j) + 2 * V / M) :
    let H := ∑ j ∈ s, μ j * a j ^ 2
    α ≤ Real.sqrt H + 18 * V / M ∧ α ^ 2 ≤ H + 72 * V / M := by
  let H := ∑ j ∈ s, μ j * a j ^ 2
  have hH : 0 ≤ H := Finset.sum_nonneg fun j hj => mul_nonneg (hμ j hj) (sq_nonneg _)
  have hH₄ : H ≤ 4 := by
    calc
      H ≤ ∑ j ∈ s, μ j * 4 := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (hμ j hj)
        nlinarith [ha j hj, ha₂ j hj]
      _ = 4 := by rw [← Finset.sum_mul, hmass]; norm_num
  have havg : (∑ j ∈ s, μ j * a j) ≤ Real.sqrt H := by
    have hcs := weighted_square_le s μ a hμ hmass
    have hs := Real.sq_sqrt hH
    have hs₀ := Real.sqrt_nonneg H
    nlinarith
  have hlinear : α ≤ Real.sqrt H + 18 * V / M := by
    linarith [show 16 * V / M + 2 * V / M = 18 * V / M by ring]
  exact ⟨hlinear, gluing_square hα hα₂ hH hH₄ hV hM hlinear⟩

/-- The exact deficit decomposition at the level of layer data.  The geometric
perimeter splitting is deliberately not a hypothesis hidden in a definition. -/
theorem deficit_decomposition {ι : Type*} (s : Finset ι)
    (h p q : ι → ℝ) (Pv n : ℝ)
    (hmass : ∑ j ∈ s, h j * p j = 1)
    (hempty : ∀ j ∈ s, p j = 0 → q j = 0) :
    (∑ j ∈ s, h j * q j) + Pv - n =
      (∑ j ∈ s, (h j * p j) * (q j / p j + p j - n)) +
      (Pv - ∑ j ∈ s, (h j * p j) * p j) := by
  have hterm (j) (hj : j ∈ s) :
      (h j * p j) * (q j / p j + p j - n) =
        h j * q j + (h j * p j) * p j - n * (h j * p j) := by
    by_cases hp : p j = 0
    · simp [hp, hempty j hj hp]
    · field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hmass]
  ring

/-- Combining decomposition, gluing, and the prism bounds. -/
theorem stack_transfer {ι : Type*} (s : Finset ι)
    (μ a d : ι → ℝ) {α V D K : ℝ}
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hV : 0 ≤ V) (hK : 144 ≤ K)
    (hp : ∀ j ∈ s, a j ^ 2 ≤ K * d j)
    (hglue : α ^ 2 ≤ (∑ j ∈ s, μ j * a j ^ 2) + 144 * V)
    (hdec : D = (∑ j ∈ s, μ j * d j) + V) :
    α ^ 2 ≤ K * D := by
  have havg := average_prism_bound s μ a d K hμ hp
  have hv := mul_le_mul_of_nonneg_right hK hV
  rw [hdec]
  nlinarith

/-- The large-deficit branch requires only the a priori asymmetry bound. -/
theorem large_deficit_bound {α D c K : ℝ}
    (hα : 0 ≤ α) (hα₂ : α ≤ 2) (hD : c ≤ D)
    (hK : 0 ≤ K) (hc : 4 ≤ K * c) : α ^ 2 ≤ K * D := by
  have h := mul_le_mul_of_nonneg_left hD hK
  nlinarith

end CubeWulff
