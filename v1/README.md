# First version

M. Barchiesi, *Quantitative stability of the cube Wulff inequality with
optimal dimensional dependence*, first version (23 November 2026): the
stability inequality with the constant `1/(72 n)`, proved by induction on the
dimension.

- [`Cube_Wulff_stability.pdf`](Cube_Wulff_stability.pdf): the paper, the
  file `Cube_Wulff_stability` posted at
  [cvgmt.sns.it/paper/8281](https://cvgmt.sns.it/paper/8281/), with its
  source [`Cube_Wulff_stability.tex`](Cube_Wulff_stability.tex).
- [`Cube_Wulff_stability_formal_verification.pdf`](Cube_Wulff_stability_formal_verification.pdf):
  a short note on what the Lean development verifies and which results from
  the literature it assumes, with its source
  [`Cube_Wulff_stability_formal_verification.tex`](Cube_Wulff_stability_formal_verification.tex).
- [`lean/`](lean): the Lean 4 / Mathlib package, library `CubeWulff`.
  [`lean/Challenge.lean`](lean/Challenge.lean) states the main theorems using
  Mathlib alone, and [`lean/README.md`](lean/README.md) maps the numbered
  results of the paper to Lean declarations.
