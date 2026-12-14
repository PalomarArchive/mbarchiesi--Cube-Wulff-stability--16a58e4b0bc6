module

public import CubeWulff.GridFibers
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite weighted anchor estimates

This is the numerical part of the gluing argument.  A height `h j` and a
section mass `p j` are assigned to each layer.  `J` is the consecutive block
of high layers, although consecutiveness is not needed for these estimates.
-/

namespace CubeWulff
namespace Anchor


variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem sum_le_of_subset_nonneg (s t : Finset ι) (f : ι → ℝ)
    (hts : t ⊆ s) (hf : ∀ j ∈ s, 0 ≤ f j) :
    (∑ j ∈ t, f j) ≤ ∑ j ∈ s, f j := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hts
    (by intro j hj _; exact hf j hj)

theorem weighted_profile (s J : Finset ι) (h p : ι → ℝ) (M η : ℝ)
    (hJs : J ⊆ s) (hM : 0 < M)
    (hh : ∀ j ∈ s, 0 ≤ h j)
    (hp : ∀ j ∈ s, 0 ≤ p j)
    (hpM : ∀ j ∈ s, p j ≤ M)
    (hmass : (∑ j ∈ s, h j * p j) = 1)
    (heta : η = ∑ j ∈ s, h j * p j * (M - p j))
    (hinside : ∀ j ∈ J, M / 4 ≤ p j)
    (houtside : ∀ j ∈ s \ J, p j ≤ 3 * M / 4) :
    (∑ j ∈ J, h j) ≤ 4 / M ∧
    (∑ j ∈ s \ J, h j * p j) ≤ 4 * η / M ∧
    (∑ j ∈ J, h j * (M - p j)) ≤ 4 * η / M := by
  have hmassJ : (∑ j ∈ J, h j * p j) ≤ 1 := by
    rw [← hmass]
    apply sum_le_of_subset_nonneg s J _ hJs
    intro j hj
    exact mul_nonneg (hh j hj) (hp j hj)
  have hlen : (∑ j ∈ J, h j) ≤ 4 / M := by
    have hterm : ∀ j ∈ J, M / 4 * h j ≤ h j * p j := by
      intro j hj
      nlinarith [mul_nonneg (hh j (hJs hj)) (sub_nonneg.mpr (hinside j hj))]
    have hs : M / 4 * (∑ j ∈ J, h j) ≤ ∑ j ∈ J, h j * p j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    apply (le_div_iff₀ hM).2
    nlinarith
  have henergy_sub (t : Finset ι) (hts : t ⊆ s) :
      (∑ j ∈ t, h j * p j * (M - p j)) ≤ η := by
    rw [heta]
    apply sum_le_of_subset_nonneg s t _ hts
    intro j hj
    exact mul_nonneg (mul_nonneg (hh j hj) (hp j hj)) (sub_nonneg.mpr (hpM j hj))
  have hout : (∑ j ∈ s \ J, h j * p j) ≤ 4 * η / M := by
    have hsJ : s \ J ⊆ s := Finset.sdiff_subset
    have hterm : ∀ j ∈ s \ J,
        M / 4 * (h j * p j) ≤ h j * p j * (M - p j) := by
      intro j hj
      have hjM := houtside j hj
      have hq : 0 ≤ h j * p j := mul_nonneg (hh j (hsJ hj)) (hp j (hsJ hj))
      nlinarith [mul_nonneg hq (show 0 ≤ M - p j - M / 4 by linarith)]
    have hs : M / 4 * (∑ j ∈ s \ J, h j * p j) ≤ η := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm).trans (henergy_sub _ hsJ)
    apply (le_div_iff₀ hM).2
    nlinarith
  have hin : (∑ j ∈ J, h j * (M - p j)) ≤ 4 * η / M := by
    have hterm : ∀ j ∈ J,
        M / 4 * (h j * (M - p j)) ≤ h j * p j * (M - p j) := by
      intro j hj
      have hq : 0 ≤ h j * (M - p j) :=
        mul_nonneg (hh j (hJs hj)) (sub_nonneg.mpr (hpM j (hJs hj)))
      nlinarith [mul_nonneg hq (sub_nonneg.mpr (hinside j hj))]
    have hs : M / 4 * (∑ j ∈ J, h j * (M - p j)) ≤ η := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm).trans (henergy_sub J hJs)
    apply (le_div_iff₀ hM).2
    nlinarith
  exact ⟨hlen, hout, hin⟩

/-- The sum of layerwise anchor errors, with `2σ` allowed on every high layer. -/
theorem weighted_mismatch (s J : Finset ι) (h p : ι → ℝ) (M η σ : ℝ)
    (hJs : J ⊆ s) (hM : 0 < M) (hσ : 0 ≤ σ)
    (hh : ∀ j ∈ s, 0 ≤ h j)
    (hp : ∀ j ∈ s, 0 ≤ p j)
    (hpM : ∀ j ∈ s, p j ≤ M)
    (hmass : (∑ j ∈ s, h j * p j) = 1)
    (heta : η = ∑ j ∈ s, h j * p j * (M - p j))
    (hinside : ∀ j ∈ J, M / 4 ≤ p j)
    (houtside : ∀ j ∈ s \ J, p j ≤ 3 * M / 4) :
    (∑ j ∈ J, h j * (M - p j + 2 * σ)) +
      (∑ j ∈ s \ J, h j * p j) ≤ 8 * (σ + η) / M := by
  obtain ⟨hlen, hout, hin⟩ :=
    weighted_profile s J h p M η hJs hM hh hp hpM hmass heta hinside houtside
  have hsplit : (∑ j ∈ J, h j * (M - p j + 2 * σ)) =
      (∑ j ∈ J, h j * (M - p j)) + 2 * σ * (∑ j ∈ J, h j) := by
    calc
      _ = ∑ j ∈ J, (h j * (M - p j) + 2 * σ * h j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hσlen : 2 * σ * (∑ j ∈ J, h j) ≤ 8 * σ / M := by
    calc
      _ ≤ 2 * σ * (4 / M) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 8 * σ / M := by ring
  rw [hsplit]
  calc
    _ ≤ 4 * η / M + 8 * σ / M + 4 * η / M := by linarith
    _ = 8 * (σ + η) / M := by ring

/-- Normalization makes the anchor-volume error the difference between the
missing mass inside the hull and the mass outside it. -/
theorem volume_error_le (s J : Finset ι) (h p : ι → ℝ) (M : ℝ)
    (hJs : J ⊆ s) (hh : ∀ j ∈ s, 0 ≤ h j)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hpM : ∀ j ∈ s, p j ≤ M)
    (hmass : (∑ j ∈ s, h j * p j) = 1) :
    |M * (∑ j ∈ J, h j) - 1| ≤
      (∑ j ∈ J, h j * (M - p j)) + (∑ j ∈ s \ J, h j * p j) := by
  have hparts : (∑ j ∈ s \ J, h j * p j) + (∑ j ∈ J, h j * p j) = 1 := by
    exact (Finset.sum_sdiff hJs).trans hmass
  have hinside : (∑ j ∈ J, h j * (M - p j)) + (∑ j ∈ J, h j * p j) =
      M * (∑ j ∈ J, h j) := by
    calc
      _ = ∑ j ∈ J, (h j * (M - p j) + h j * p j) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ j ∈ J, M * h j := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [Finset.mul_sum]
  have ha : 0 ≤ ∑ j ∈ J, h j * (M - p j) := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hh j (hJs hj)) (sub_nonneg.mpr (hpM j (hJs hj)))
  have hb : 0 ≤ ∑ j ∈ s \ J, h j * p j := by
    apply Finset.sum_nonneg
    intro j hj
    have hjs := Finset.sdiff_subset hj
    exact mul_nonneg (hh j hjs) (hp j hjs)
  have hid : M * (∑ j ∈ J, h j) - 1 =
      (∑ j ∈ J, h j * (M - p j)) - (∑ j ∈ s \ J, h j * p j) := by
    linarith
  rw [hid]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The resizing cost is at most a second copy of the profile mismatch. -/
theorem weighted_mismatch_with_resizing (s J : Finset ι) (h p : ι → ℝ)
    (M η σ : ℝ) (hJs : J ⊆ s) (hM : 0 < M) (hσ : 0 ≤ σ)
    (hh : ∀ j ∈ s, 0 ≤ h j) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hpM : ∀ j ∈ s, p j ≤ M)
    (hmass : (∑ j ∈ s, h j * p j) = 1)
    (heta : η = ∑ j ∈ s, h j * p j * (M - p j))
    (hinside : ∀ j ∈ J, M / 4 ≤ p j)
    (houtside : ∀ j ∈ s \ J, p j ≤ 3 * M / 4) :
    (∑ j ∈ J, h j * (M - p j + 2 * σ)) +
      (∑ j ∈ s \ J, h j * p j) + |M * (∑ j ∈ J, h j) - 1| ≤
        16 * (σ + η) / M := by
  have hmis := weighted_mismatch s J h p M η σ hJs hM hσ hh hp hpM
    hmass heta hinside houtside
  have hvol := volume_error_le s J h p M hJs hh hp hpM hmass
  have hprof := weighted_profile s J h p M η hJs hM hh hp hpM hmass
    heta hinside houtside
  have hσpos : 0 ≤ 8 * σ / M := by positivity
  have hvol' : |M * (∑ j ∈ J, h j) - 1| ≤ 8 * (σ + η) / M := by
    calc
      _ ≤ (∑ j ∈ J, h j * (M - p j)) + (∑ j ∈ s \ J, h j * p j) := hvol
      _ ≤ 4 * η / M + 4 * η / M := add_le_add hprof.2.2 hprof.2.1
      _ = 8 * η / M := by ring
      _ ≤ 8 * η / M + 8 * σ / M := by linarith
      _ = 8 * (σ + η) / M := by ring
  calc
    _ ≤ 8 * (σ + η) / M + 8 * (σ + η) / M := by linarith
    _ = 16 * (σ + η) / M := by ring

end Anchor
end CubeWulff
