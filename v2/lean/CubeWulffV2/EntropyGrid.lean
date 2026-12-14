module

public import CubeWulffV2.RectangularGrid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Sections 2 and 3 on a rectangular grid: runs, marginals, and the quantities
`M_i`, `S`, `H`, `T`, `w` of equations (15)–(27), as finite sums over cells.

A finite union of boxes is a union of cells `A` of a rectangular grid `G`. The
one-dimensional section through a cell `c` in direction `i` is the line of cells
`Function.update c i t`. Its maximal intervals are the runs. -/

namespace CubeWulffV2

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

/-- Width of the `m`-th interval of the grid in direction `i`. -/
def stepWidth (i : Fin n) (m : Fin (G.count i)) : ℝ :=
  G.cut i m.succ - G.cut i m.castSucc

/-- The position `m` lies in the run of `A` through the cell `c` in direction
`i`: every cell of the line through `c` between the positions `c i` and `m`
is occupied. -/
def InRun (A : Finset G.Index) (c : G.Index) (i : Fin n) (m : Fin (G.count i)) : Prop :=
  ∀ t : Fin (G.count i), min (c i) m ≤ t → t ≤ max (c i) m → Function.update c i t ∈ A

open Classical in
/-- The positions of the run of `A` through `c` in direction `i`. It is empty
when `c ∉ A`. This is the interval `C_i(x)` of (16). -/
noncomputable def run (A : Finset G.Index) (c : G.Index) (i : Fin n) :
    Finset (Fin (G.count i)) :=
  Finset.univ.filter (G.InRun A c i)

/-- The length `|C_i(x)|` of the run through `c` in direction `i`. -/
noncomputable def runLength (A : Finset G.Index) (c : G.Index) (i : Fin n) : ℝ :=
  ∑ m ∈ G.run A c i, G.stepWidth i m

/-- `M_i = ∫_E a_i dx`, equation (18): the integrated number of runs in direction `i`. -/
noncomputable def runArea (A : Finset G.Index) (i : Fin n) : ℝ :=
  ∑ c ∈ A, G.cellMass c / G.runLength A c i

open Classical in
/-- The marginal `p_B` of (the proof of) Lemma 1 at the cell `c`: the measure of
the slice of the set over the `B`-coordinates of `c`. -/
noncomputable def marginal (A : Finset G.Index) (B : Finset (Fin n)) (c : G.Index) : ℝ :=
  ∑ c' ∈ A.filter (fun c' => ∀ k ∈ B, c' k = c k), ∏ k ∈ Bᶜ, G.width c' k

/-- `S = ∑ log M_i`, equation (21). -/
noncomputable def entropyS (A : Finset G.Index) : ℝ :=
  ∑ i, Real.log (G.runArea A i)

/-- `H = ∑ ∫_E log a_i dx`, equation (21), with `a_i = 1 / |C_i|`. -/
noncomputable def entropyH (A : Finset G.Index) : ℝ :=
  -∑ i, ∑ c ∈ A, G.cellMass c * Real.log (G.runLength A c i)

/-- `T = -∫_E log (∏ p_i(x_i)) dx`, equation (22). -/
noncomputable def entropyT (A : Finset G.Index) : ℝ :=
  -∑ c ∈ A, G.cellMass c * ∑ i, Real.log (G.marginal A {i} c)

/-- `w = ∑ ∫_E (1 - a_i)_+ dx`, equation (27). -/
noncomputable def excess (A : Finset G.Index) : ℝ :=
  ∑ i, ∑ c ∈ A, G.cellMass c * max (1 - 1 / G.runLength A c i) 0

/-- The deficit `∑ M_i - n` of (15). -/
noncomputable def gridDeficit (A : Finset G.Index) : ℝ :=
  ∑ i, G.runArea A i - n

open Classical in
/-- The measure `|E ∩ B_C|` for the box `B_C` whose `i`-th side is the run
through the cell `C i` in direction `i`. -/
noncomputable def boxMass (A : Finset G.Index) (C : Fin n → G.Index) : ℝ :=
  ∑ c ∈ A.filter (fun c => ∀ i, c i ∈ G.run A (C i) i), G.cellMass c

/-- The bound `∑ (|C_i| - 1)_+ ∏_{j ≠ i} |C_j|` for `|B_C \ Q_C|`. -/
noncomputable def boxCut (A : Finset G.Index) (C : Fin n → G.Index) : ℝ :=
  ∑ i, max (G.runLength A (C i) i - 1) 0 *
    ∏ j ∈ Finset.univ.erase i, G.runLength A (C j) j

end RectangularGrid

end CubeWulffV2
