/-
Adapted from PDEFoundation/FunctionalInequalities/PrekopaLeindler/Induction.lean
in EllipticRegularityLean by Scott Armstrong, Tuomo Kuusi and Amélie Loher.
Upstream revision: 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. License: Apache-2.0.
Relocated the imports and namespace, and used CubeWulffV2.Space for the coordinate space.
-/
module

public import CubeWulffV2.Asymmetry
public import CubeWulffV2.PrekopaLeindler.OneDim

/-!
# Prékopa--Leindler in `Space d` for `[0,∞]`-valued measurable functions

Induction on the dimension via the splitting `Space (d + 1) ≃ ℝ × Space d` and Tonelli.
-/

@[expose] public section

namespace CubeWulffV2.PrekopaLeindler

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- The splitting `Space (d+1) ≃ ℝ × Space d` commutes with convex combinations. -/
theorem splitting_symm_combo (d : ℕ) (l : ℝ) (p q : ℝ × Space d) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
        (l • p + (1 - l) • q) =
      l • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p +
        (1 - l) • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm q := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;>
    simp [MeasurableEquiv.piFinSuccAbove]

/-- Prékopa--Leindler in `Space d` for measurable `[0,∞]`-valued functions. -/
theorem ennreal_vec (d : ℕ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {f g k : Space d → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ k (l • x + (1 - l) • y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, k x := by
  induction d with
  | zero =>
    have h := hyp default default
    have hv : (volume : Measure (Space 0)) univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    have e : ∀ u : Space 0 → ℝ≥0∞, ∫⁻ x, u x = u default := fun u => by
      rw [lintegral_unique, hv, mul_one]; exact congrArg u (Subsingleton.elim _ _)
    rw [e, e, e]
    have hd : (l • (default : Space 0) + (1 - l) • default) = default := Subsingleton.elim _ _
    rwa [hd] at h
  | succ d ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0 with he
    have hmp : MeasurePreserving e.symm (volume : Measure (ℝ × Space d)) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have hint : ∀ u : Space (d + 1) → ℝ≥0∞, Measurable u →
        ∫⁻ x, u x = ∫⁻ x1 : ℝ, ∫⁻ x' : Space d, u (e.symm (x1, x')) := by
      intro u hu
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding u, Measure.volume_eq_prod]
      exact lintegral_prod _ (hu.comp e.symm.measurable).aemeasurable
    have hm : ∀ u : Space (d + 1) → ℝ≥0∞, Measurable u →
        Measurable fun x1 : ℝ => ∫⁻ x' : Space d, u (e.symm (x1, x')) := fun u hu =>
      (hu.comp e.symm.measurable).lintegral_prod_right'
    have hfib : ∀ x1 y1 : ℝ, (∫⁻ x' : Space d, f (e.symm (x1, x'))) ^ l *
        (∫⁻ y' : Space d, g (e.symm (y1, y'))) ^ (1 - l) ≤
        ∫⁻ z : Space d, k (e.symm (l • x1 + (1 - l) • y1, z)) := fun x1 y1 => by
      refine ih (f := fun x' => f (e.symm (x1, x'))) (g := fun y' => g (e.symm (y1, y')))
        (k := fun z => k (e.symm (l • x1 + (1 - l) • y1, z)))
        (hf.comp (e.symm.measurable.comp measurable_prodMk_left))
        (hg.comp (e.symm.measurable.comp measurable_prodMk_left))
        (hk.comp (e.symm.measurable.comp measurable_prodMk_left)) fun x' y' => ?_
      have h := hyp (e.symm (x1, x')) (e.symm (y1, y'))
      rw [← splitting_symm_combo] at h
      exact h
    rw [hint f hf, hint g hg, hint k hk]
    exact oneDim hl0 hl1 (hm f hf) (hm g hg) (hm k hk) hfib

end CubeWulffV2.PrekopaLeindler
