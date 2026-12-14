module

public import CubeWulffV2.ConcentrationGeometry
public import CubeWulffV2.Target
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Pointwise

@[expose] public section

/-! The small-radius converse to the concentration estimate. The geometric input
for a fixed regular domain is the outer Minkowski-content identity. -/

namespace CubeWulffV2

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-- The small-radius hypothesis in the converse, in additive volume form. -/
def HasSmallRadiusGap {n : ℕ} (E : Set (Space n)) (c : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ENNReal.ofReal ((1 + r) ^ n + c * r * alpha n E ^ 2) ≤ volume (cubeExpansion n E r)

/-- The anisotropic outer Minkowski-content identity for the closed cube, in
the distributional perimeter convention of the manuscript. -/
def HasClosedCubeMinkowskiContent {n : ℕ} (E : Set (Space n)) : Prop :=
  Tendsto (fun r : ℝ => ((volume (E + closure (scaledCube n r 0))).toReal -
    (volume E).toReal) / r) (𝓝[>] 0) (𝓝 (perimeter E))

/-- For an open summand the open and closed cubes give the same expansion. -/
theorem add_closedCube_eq_cubeExpansion {n : ℕ} {E : Set (Space n)} (hE : IsOpen E) (r : ℝ) :
    E + closure (scaledCube n r 0) = cubeExpansion n E r :=
  hE.add_closure _

private theorem volume_cubeExpansion_ne_top_of_bounded {n : ℕ} {E : Set (Space n)}
    (hE : Bornology.IsBounded E) (r : ℝ) : volume (cubeExpansion n E r) ≠ ⊤ := by
  have hcube : scaledCube n r 0 ⊆ Icc (fun _ => -(r / 2)) (fun _ => r / 2) := by
    intro x hx
    constructor
    · intro i
      simpa using (hx i (mem_univ i)).1.le
    · intro i
      simpa using (hx i (mem_univ i)).2.le
  exact (isBounded_add hE (isCompact_Icc.isBounded.subset hcube)).measure_lt_top.ne

/-- A small-radius bound for a single unit-volume representative yields the
same coefficient in the perimeter deficit whenever its outer content is known. -/
theorem deficit_ge_of_smallRadiusGap {n : ℕ} {E : Set (Space n)} {c : ℝ}
    (hopen : IsOpen E) (hbounded : Bornology.IsBounded E) (hvol : volume E = 1)
    (hcontent : HasClosedCubeMinkowskiContent E) (hgap : HasSmallRadiusGap E c) :
    c * alpha n E ^ 2 ≤ deficit E := by
  have hder := (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow n).tendsto_slope_zero_right
  have hcube : Tendsto (fun r : ℝ => ((1 + r) ^ n - 1) / r) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hder
  have hlimit : Tendsto (fun r : ℝ => ((volume (cubeExpansion n E r)).toReal - 1) / r)
      (𝓝[>] 0) (𝓝 (perimeter E)) := by
    simpa only [HasClosedCubeMinkowskiContent, add_closedCube_eq_cubeExpansion hopen,
      hvol, ENNReal.toReal_one] using hcontent
  have hle : (n : ℝ) + c * alpha n E ^ 2 ≤ perimeter E := by
    apply le_of_tendsto_of_tendsto (hcube.add_const _) hlimit
    filter_upwards [hgap, self_mem_nhdsWithin] with r hv hr
    have hr' : 0 < r := hr
    have hv' := (ENNReal.ofReal_le_iff_le_toReal (volume_cubeExpansion_ne_top_of_bounded hbounded r)).mp hv
    change ((1 + r) ^ n - 1) / r + c * alpha n E ^ 2 ≤ _
    field_simp [hr'.ne']
    linarith
  simpa only [deficit] using (le_sub_iff_add_le'.mpr hle)

/-- A bounded open set which, in linear coordinates near each boundary point,
lies above a Lipschitz graph. Connectedness is unnecessary for the converse. -/
def IsBoundedLipschitzOpenSet {m : ℕ} (E : Set (Space (m + 1))) : Prop :=
  IsOpen E ∧ Bornology.IsBounded E ∧ ∀ x ∈ frontier E,
    ∃ (T : Space (m + 1) ≃L[ℝ] Space (m + 1)) (f : Space m → ℝ) (K : ℝ≥0),
      LipschitzWith K f ∧ ∀ᶠ y in 𝓝 x,
        y ∈ E ↔ f (Fin.init (T (y - x))) < T (y - x) (Fin.last m)

/-- The pointwise converse for bounded Lipschitz open sets. The geometric input
is the closed-cube specialization of the classical outer-content identity
(Chambolle–Lisini–Lussardi, Theorem 3.4 and Remark 3.6). -/
theorem boundedLipschitz_deficit_ge_of_smallRadiusGap {m : ℕ}
    (hcontent : ∀ F : Set (Space (m + 1)), IsBoundedLipschitzOpenSet F → HasClosedCubeMinkowskiContent F)
    {E : Set (Space (m + 1))} (hE : IsBoundedLipschitzOpenSet E)
    (hvol : volume E = 1) {c : ℝ} (hgap : HasSmallRadiusGap E c) :
    c * alpha (m + 1) E ^ 2 ≤ deficit E :=
  deficit_ge_of_smallRadiusGap hE.1 hE.2.1 hvol (hcontent E hE) hgap

end CubeWulffV2
