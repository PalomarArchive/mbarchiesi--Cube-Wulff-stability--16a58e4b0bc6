module

public import CubeWulffV2.Products.Basics
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Metrizable.Basic

@[expose] public section

/-! A countable family of test fields computes the anisotropic perimeter of every
set of finite measure. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d : ℕ}

namespace NormingFamily

/-- The divergence vanishes outside the topological support. -/
theorem divergence_of_notMem_tsupport {X : Block d → Block d} {ζ : Block d}
    (h : ζ ∉ tsupport X) : divergence X ζ = 0 := by
  rw [divergence, fderiv_of_notMem_tsupport ℝ h]
  simp

/-- For a fixed radius `R`, a sequence of test fields whose divergences approximate
uniformly the divergence of every test field supported in the closed ball of radius `R`. -/
theorem exists_seq_approx {L : Set (Block d)} (hL : (0 : Block d) ∈ closure L) (R : ℕ) :
    ∃ Y : ℕ → Block d → Block d, (∀ n, IsTestField L (Y n)) ∧
      ∀ X : Block d → Block d, IsTestField L X →
        tsupport X ⊆ Metric.closedBall (0 : Block d) R →
        ∀ ε > 0, ∃ n, ∀ ζ, |divergence X ζ - divergence (Y n) ζ| ≤ ε := by
  classical
  set B := Metric.closedBall (0 : Block d) R with hB
  let T := {X : Block d → Block d // IsTestField L X ∧ tsupport X ⊆ B}
  let Φ : T → C(B, ℝ) := fun X =>
    ⟨fun z => divergence X.1 z, (continuous_divergence X.2.1.contDiff).comp continuous_subtype_val⟩
  have hsep : TopologicalSpace.IsSeparable (range Φ) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  obtain ⟨D, hDsub, hDc, hDdense⟩ := hsep.exists_countable_dense_subset
  let X0 : T := ⟨fun _ => 0, isTestField_zero hL, by simp⟩
  have hDne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hDdense (mem_range_self X0)
    rw [h, closure_empty] at this
    exact this
  obtain ⟨f, rfl⟩ := hDc.exists_eq_range hDne
  have hf : ∀ n, ∃ Y : T, Φ Y = f n := fun n => hDsub (mem_range_self n)
  choose Y hY using hf
  refine ⟨fun n => (Y n).1, fun n => (Y n).2.1, fun X hX hXs ε hε => ?_⟩
  obtain ⟨b, ⟨n, rfl⟩, hb⟩ :=
    Metric.mem_closure_iff.1 (hDdense (mem_range_self (⟨X, hX, hXs⟩ : T))) ε hε
  refine ⟨n, fun ζ => ?_⟩
  by_cases hζ : ζ ∈ B
  · have h1 := ContinuousMap.dist_apply_le_dist (f := Φ ⟨X, hX, hXs⟩) (g := f n) ⟨ζ, hζ⟩
    rw [← hY n] at h1
    rw [← Real.dist_eq]
    exact h1.trans (by rw [← hY n] at hb; exact hb.le)
  · have hX0 : divergence X ζ = 0 := divergence_of_notMem_tsupport fun h => hζ (hXs h)
    have hY0 : divergence (Y n).1 ζ = 0 :=
      divergence_of_notMem_tsupport fun h => hζ ((Y n).2.2 h)
    rw [hX0, hY0]
    simpa using hε.le

end NormingFamily

theorem exists_countable_norming_family {L : Set (Block d)} (hL : (0 : Block d) ∈ closure L) :
    ∃ η : ℕ → Block d → Block d, (∀ k, IsTestField L (η k)) ∧
      ∀ F : Set (Block d), volume F ≠ ∞ →
        anisoPerimeter L F = ⨆ k, ENNReal.ofReal (∫ ζ in F, divergence (η k) ζ) := by
  choose Y hYt hYa using NormingFamily.exists_seq_approx hL
  refine ⟨fun k => Y (Nat.unpair k).1 (Nat.unpair k).2, fun k => hYt _ _, fun F hF => ?_⟩
  refine le_antisymm ?_ (iSup_le fun k => le_anisoPerimeter (hYt _ _))
  refine iSup₂_le fun X hX => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨R₀, hR₀⟩ := hX.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Block d)
  have hXs : tsupport X ⊆ Metric.closedBall (0 : Block d) (⌈R₀⌉₊ : ℕ) :=
    hR₀.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil R₀))
  set v := (volume F).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  set δ : ℝ := (ε : ℝ) / (v + 1) with hδ
  have hδpos : 0 < δ := div_pos (by exact_mod_cast hε) (by linarith)
  obtain ⟨n, hn⟩ := hYa ⌈R₀⌉₊ X hX hXs δ hδpos
  have hYn := hYt ⌈R₀⌉₊ n
  have hint : ∫ ζ in F, divergence X ζ ≤ (∫ ζ in F, divergence (Y ⌈R₀⌉₊ n) ζ) + δ * v := by
    have hIX := (integrable_divergence hX.contDiff hX.hasCompactSupport).integrableOn (s := F)
    have hIY := (integrable_divergence hYn.contDiff hYn.hasCompactSupport).integrableOn (s := F)
    have h1 : ‖∫ ζ in F, (divergence X ζ - divergence (Y ⌈R₀⌉₊ n) ζ)‖ ≤ δ * volume.real F :=
      norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 hF) fun ζ _ => by
        rw [Real.norm_eq_abs]; exact hn ζ
    rw [integral_sub hIX hIY, Real.norm_eq_abs] at h1
    have h2 := (le_abs_self _).trans h1
    rw [Measure.real, ← hv] at h2
    linarith
  have hδv : δ * v ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ ε := ε.2
    nlinarith
  calc ENNReal.ofReal (∫ ζ in F, divergence X ζ)
      ≤ ENNReal.ofReal ((∫ ζ in F, divergence (Y ⌈R₀⌉₊ n) ζ) + δ * v) := ENNReal.ofReal_le_ofReal hint
    _ ≤ ENNReal.ofReal (∫ ζ in F, divergence (Y ⌈R₀⌉₊ n) ζ) + ENNReal.ofReal (δ * v) :=
        ENNReal.ofReal_add_le
    _ ≤ (⨆ k, ENNReal.ofReal (∫ ζ in F, divergence
          (Y (Nat.unpair k).1 (Nat.unpair k).2) ζ)) + ε := by
        gcongr
        · refine le_trans ?_ (le_iSup _ (Nat.pair ⌈R₀⌉₊ n))
          simp only [Nat.unpair_pair]
          exact le_rfl
        · calc ENNReal.ofReal (δ * v) ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hδv
            _ = ε := ENNReal.ofReal_coe_nnreal

end CubeWulffV2
