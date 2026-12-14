module

public import CubeWulffV2.Target
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

/-!
# Appendix A (Cartesian products): definitions

The anisotropic perimeter with respect to an open bounded convex set `K`
containing the origin is defined distributionally,
`P_K(E) = sup { ∫_E div X : X ∈ C¹_c(V; V), X(x) ∈ closure K for all x }`.
With the convention `Dχ_E = -ν_E H^{N-1}⌞∂*E` of the paper this is the dual
form of `∫_{∂*E} h_K(ν_E) dH^{N-1}`; the reduced-boundary representation is not
formalised. For the cube it reduces to the perimeter of `Target.lean`.

The ambient space of the appendix is `ℝ^N = (ℝ^d)^m`, written
`ProdSpace d m = Fin m → Fin d → ℝ`, with blocks `Block d = Fin d → ℝ`.
-/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The divergence of a vector field: the trace of its derivative. -/
noncomputable def divergence (X : V → V) (x : V) : ℝ :=
  LinearMap.trace ℝ V (fderiv ℝ X x).toLinearMap

/-- Admissible fields in the dual definition of `P_K`: compactly supported
`C¹` vector fields with values in the closure of `K`. -/
structure IsTestField (K : Set V) (X : V → V) : Prop where
  contDiff : ContDiff ℝ 1 X
  hasCompactSupport : HasCompactSupport X
  mem_closure : ∀ x, X x ∈ closure K

/-- The assumptions on a Wulff shape in Appendix A: open, bounded, convex,
containing the origin. -/
structure IsWulffShape (K : Set V) : Prop where
  isOpen : IsOpen K
  isBounded : Bornology.IsBounded K
  convex : Convex ℝ K
  zero_mem : (0 : V) ∈ K

variable [MeasureSpace V]

/-- The anisotropic perimeter `P_K(E)`, possibly infinite. -/
noncomputable def anisoPerimeter (K E : Set V) : ℝ≥0∞ :=
  ⨆ (X : V → V) (_ : IsTestField K X), ENNReal.ofReal (∫ x in E, divergence X x)

/-- The asymmetry `A_K(E) = inf_z |E △ (z + K)|` of a set with `|E| = |K|`. -/
noncomputable def anisoAsymmetry (K E : Set V) : ℝ :=
  ⨅ z : V, (volume (E ∆ (z +ᵥ K))).toReal

end General

/-- A block `ℝ^d`. -/
abbrev Block (d : ℕ) := Fin d → ℝ

/-- The space `ℝ^N = (ℝ^d)^m`, with `N = d m`. -/
abbrev ProdSpace (d m : ℕ) := Fin m → Fin d → ℝ

variable {d m : ℕ}

/-- The section `E^i_y` of `E` parallel to the `i`-th block, through the point `x`.
It does not depend on the block `x i`. -/
def blockSection (E : Set (ProdSpace d m)) (i : Fin m) (x : ProdSpace d m) : Set (Block d) :=
  {ζ | Function.update x i ζ ∈ E}

/-- The measure `v_i` of the section through `x`. -/
noncomputable def sectionVolume (E : Set (ProdSpace d m)) (i : Fin m) (x : ProdSpace d m) : ℝ :=
  (volume (blockSection E i x)).toReal

/-- The marginal density `p_i` of `E` on the `i`-th block. -/
noncomputable def blockMarginal (E : Set (ProdSpace d m)) (i : Fin m) (ζ : Block d) : ℝ :=
  (lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
    (E.indicator fun _ => (1 : ℝ≥0∞)) (Function.update 0 i ζ)).toReal

/-- The divergence of a `Block`-valued map in the variables of the `i`-th block. -/
noncomputable def blockDivergence (i : Fin m) (ξ : ProdSpace d m → Block d)
    (x : ProdSpace d m) : ℝ :=
  divergence (fun ζ : Block d => ξ (Function.update x i ζ)) (x i)

/-- Admissible fields for the part of the perimeter in the directions of one block. -/
structure IsBlockTestField (L : Set (Block d)) (ξ : ProdSpace d m → Block d) : Prop where
  contDiff : ContDiff ℝ 1 ξ
  hasCompactSupport : HasCompactSupport ξ
  mem_closure : ∀ x, ξ x ∈ closure L

/-- The part `∫_{∂*E} h_{K_i}(ν_{E,i})` of the perimeter in the directions of the
`i`-th block, in dual form. -/
noncomputable def blockPerimeter (L : Set (Block d)) (i : Fin m) (E : Set (ProdSpace d m)) :
    ℝ≥0∞ :=
  ⨆ (ξ : ProdSpace d m → Block d) (_ : IsBlockTestField L ξ),
    ENNReal.ofReal (∫ x in E, blockDivergence i ξ x)

/-- The integral `∫ P_{K_i}(E^i_y) dy` of the perimeters of the sections parallel
to the `i`-th block, as in (49). -/
noncomputable def slicedPerimeter (L : Set (Block d)) (i : Fin m) (E : Set (ProdSpace d m)) :
    ℝ≥0∞ :=
  lmarginal (fun _ : Fin m => (volume : Measure (Block d))) {i}ᶜ
    (fun x => anisoPerimeter L (blockSection E i x)) 0

/-- The quantity `ψ(a) + a δ` of Lemma 7 for a set `F ⊂ ℝ^d`, with
`a = |F|^{-1/d}` and `δ = δ_L(F)`; it equals `P_L(F) / (d |F|) - 1 + log |F| / d`. -/
noncomputable def fitDeficit (L F : Set (Block d)) : ℝ :=
  (anisoPerimeter L F).toReal / (d * (volume F).toReal) - 1 + Real.log (volume F).toReal / d

/-- The quantity `ψ(a_i) + a_i δ_i` of (47) at the section through `x`. -/
noncomputable def sectionDeficit (L : Set (Block d)) (E : Set (ProdSpace d m)) (i : Fin m)
    (x : ProdSpace d m) : ℝ :=
  fitDeficit L (blockSection E i x)

/-- The quantity `τ_i = inf_z ∫_{ℝ^d ∖ (z + K_i)} p_i` of the proof of Theorem 3. -/
noncomputable def marginalOutside (L : Set (Block d)) (E : Set (ProdSpace d m)) (i : Fin m) : ℝ :=
  ⨅ z : Block d, ∫ ζ in (z +ᵥ L)ᶜ, blockMarginal E i ζ

/-- The constant `γ = 1 - e^{-1}` of Lemma 8. -/
noncomputable def tiltConstant : ℝ := 1 - Real.exp (-1)

/-- The constant `C_0(d)` of (51): the Figalli–Maggi–Pratelli constant for
`d ≥ 2`, and `2` for `d = 1`. -/
noncomputable def fmpConstant (d : ℕ) : ℝ :=
  if d = 1 then 2 else 181 * (d : ℝ) ^ 7 / (2 - 2 ^ (((d : ℝ) - 1) / d)) ^ ((3 : ℝ) / 2)

/-- The constant `Λ_d` of (52). -/
noncomputable def fitConstant (d : ℕ) : ℝ :=
  max (Real.sqrt (fmpConstant d ^ 2 / 2 + 2 * (d : ℝ) ^ 2)) (1 / Real.sqrt (Real.log 2 - 1 / 2))

/-- The constant `c_d` of (58). -/
noncomputable def productConstant (d : ℕ) : ℝ :=
  d * tiltConstant ^ 2 / (4 * (1 + fitConstant d / Real.sqrt d) ^ 2)

/-- The quantitative Wulff inequality in `ℝ^d` with constant `C`, for Wulff
shapes of unit volume: `A_L(F)² ≤ C² δ_L(F)`, where
`A_L(F) = inf_z |F △ (z + r L)| / |F|` with `r = |F|^{1/d}` and
`δ_L(F) = P_L(F) / (d |F|^{(d-1)/d}) - 1`. In particular it contains the Wulff
inequality `δ_L(F) ≥ 0`. For `d ≥ 2` and `C = C_0(d)` this is Theorem 1.1 of
Figalli–Maggi–Pratelli, the external premise of Appendix A. -/
def QuantitativeWulff (d : ℕ) (C : ℝ) : Prop :=
  ∀ L : Set (Block d), IsWulffShape L → volume L = 1 →
    ∀ F : Set (Block d), MeasurableSet F → volume F ≠ 0 → volume F ≠ ∞ →
      anisoPerimeter L F ≠ ∞ →
      (⨅ z : Block d,
          (volume (F ∆ (z +ᵥ ((volume F).toReal ^ ((1 : ℝ) / d)) • L))).toReal) ^ 2 ≤
        C ^ 2 * (volume F).toReal ^ 2 *
          ((anisoPerimeter L F).toReal / (d * (volume F).toReal ^ (((d : ℝ) - 1) / d)) - 1)

end CubeWulffV2
