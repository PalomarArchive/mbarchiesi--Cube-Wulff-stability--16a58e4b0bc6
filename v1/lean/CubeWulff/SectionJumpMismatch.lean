module

public import CubeWulff.BoxStackDecomposition

@[expose] public section

/-! The jump formula for the vertical perimeter of a prescribed stack, and continuity
of its interface mismatch under volume-preserving approximation of its sections. -/

namespace CubeWulff

open Filter MeasureTheory Set
open scoped symmDiff Topology

/-- Equation (13) defines the vertical contribution using the two end sections and
the symmetric difference at each internal interface. -/
noncomputable def sectionJumpVerticalPerimeter {m N : ℕ}
    (R : Fin (N + 1) → Set (Space m)) : ℝ :=
  ((volume (R 0)).toReal + (volume (R (Fin.last N))).toReal +
    ∑ i : Fin N, (volume (R i.castSucc ∆ R i.succ)).toReal) / 2

/-- Equation (17), with the vertical term defined by the section jumps. -/
noncomputable def sectionJumpMismatch {m N : ℕ} (R : Fin (N + 1) → Set (Space m))
    (a : Fin (N + 2) → ℝ) : ℝ :=
  sectionJumpVerticalPerimeter R -
    ∑ j, (a j.succ - a j.castSucc) * (volume (R j)).toReal * (volume (R j)).toReal

/-- On finite box unions, the jump formula agrees with the distributional
vertical contribution to the interface mismatch. -/
theorem boxStackInterfaceMismatch_eq_sectionJumpMismatch {m N : ℕ}
    (R : Fin (N + 1) → Set (Space m)) (a : Fin (N + 2) → ℝ)
    (ha : StrictMono a) (hR : ∀ j, IsFiniteBoxUnion (R j)) :
    boxStackInterfaceMismatch R a = sectionJumpMismatch R a := by
  simp only [boxStackInterfaceMismatch, sectionJumpMismatch, sectionJumpVerticalPerimeter,
    boxStack_vertical_variation_eq_section_symmDiff R a ha hR]

private theorem symmDiff_volume_le {m : ℕ} (s t u v : Set (Space m))
    (hs : volume s ≠ ⊤) (ht : volume t ≠ ⊤)
    (hu : volume u ≠ ⊤) (hv : volume v ≠ ⊤) :
    (volume (s ∆ t)).toReal ≤ (volume (u ∆ v)).toReal +
      ((volume (s ∆ u)).toReal + (volume (t ∆ v)).toReal) := by
  have h : volume (s ∆ t) ≤ volume (s ∆ u) + (volume (u ∆ v) + volume (v ∆ t)) :=
    (measure_symmDiff_le s u t).trans (add_le_add_right (measure_symmDiff_le u v t) _)
  have hs' := measure_symmDiff_ne_top (μ := volume) hs hu
  have hu' := measure_symmDiff_ne_top (μ := volume) hu hv
  have hv' := measure_symmDiff_ne_top (μ := volume) hv ht
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hs', ENNReal.add_ne_top.mpr ⟨hu', hv'⟩⟩) h
  rw [ENNReal.toReal_add hs' (ENNReal.add_ne_top.mpr ⟨hu', hv'⟩), ENNReal.toReal_add hu' hv',
    symmDiff_comm v t] at hreal
  linarith

/-- Volume-preserving approximation in symmetric difference preserves the jump
interface mismatch in the limit. The sections may include empty layers. -/
theorem tendsto_sectionJumpMismatch {m N : ℕ} {R : Fin (N + 1) → Set (Space m)}
    {S : ℕ → Fin (N + 1) → Set (Space m)} (a : Fin (N + 2) → ℝ)
    (hfin : ∀ j, volume (R j) ≠ ⊤) (hvol : ∀ k j, volume (S k j) = volume (R j))
    (hdist : ∀ j, Tendsto (fun k => (volume (S k j ∆ R j)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k => sectionJumpMismatch (S k) a) atTop (𝓝 (sectionJumpMismatch R a)) := by
  have hS (k : ℕ) (j : Fin (N + 1)) : volume (S k j) ≠ ⊤ := hvol k j ▸ hfin j
  have hjump (i : Fin N) :
      Tendsto (fun k => (volume (S k i.castSucc ∆ S k i.succ)).toReal) atTop
        (𝓝 (volume (R i.castSucc ∆ R i.succ)).toReal) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have herror := (hdist i.castSucc).add (hdist i.succ)
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa only [add_zero] using herror)
    intro k
    rw [Real.dist_eq, abs_le]
    have h₁ := symmDiff_volume_le (S k i.castSucc) (S k i.succ) (R i.castSucc) (R i.succ)
      (hS k _) (hS k _) (hfin _) (hfin _)
    have h₂ := symmDiff_volume_le (R i.castSucc) (R i.succ) (S k i.castSucc) (S k i.succ)
      (hfin _) (hfin _) (hS k _) (hS k _)
    rw [symmDiff_comm (R i.castSucc) (S k i.castSucc),
      symmDiff_comm (R i.succ) (S k i.succ)] at h₂
    constructor <;> linarith
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hjump i)
  simpa only [sectionJumpMismatch, sectionJumpVerticalPerimeter, hvol] using
    ((tendsto_const_nhds.add hsum).div_const (2 : ℝ)).sub tendsto_const_nhds

end CubeWulff
