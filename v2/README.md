# Second version

M. Barchiesi, *Quantitative stability of the cube Wulff inequality with
optimal dimensional dependence*, second version: an entropy argument
replaces the induction on the dimension, the constant improves to `1/(4 n)`,
and Appendix A treats Cartesian products of convex sets.

- [`Cube_Wulff_stability_v2.pdf`](Cube_Wulff_stability_v2.pdf): the paper,
  the file `Cube_Wulff_stability_v2` posted at
  [cvgmt.sns.it/paper/8281](https://cvgmt.sns.it/paper/8281/), with its
  source [`Cube_Wulff_stability_v2.tex`](Cube_Wulff_stability_v2.tex).
- [`Cube_Wulff_stability_v2_formal_verification.pdf`](Cube_Wulff_stability_v2_formal_verification.pdf):
  a short note on what the Lean development verifies and which results from
  the literature it assumes, with its source
  [`Cube_Wulff_stability_v2_formal_verification.tex`](Cube_Wulff_stability_v2_formal_verification.tex).
- [`lean/`](lean): the Lean 4 / Mathlib package, library `CubeWulffV2`.
  [`lean/Challenge.lean`](lean/Challenge.lean) states the main theorems using
  Mathlib alone, and [`lean/README.md`](lean/README.md) maps the numbered
  results of the paper to Lean declarations.
