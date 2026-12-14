# Quantitative stability of the cube Wulff inequality: Lean formalization

Lean 4 / Mathlib formalizations of both versions of the paper

> M. Barchiesi, *Quantitative stability of the cube Wulff inequality with
> optimal dimensional dependence*, preprint (2026),
> <https://cvgmt.sns.it/paper/8281/>.

The preprint page carries two files. The first version
(`Cube_Wulff_stability`, 23 November 2026) proves the stability inequality
with the constant `1/(72 n)` by induction on the dimension. The second version
(`Cube_Wulff_stability_v2`) replaces the induction with an entropy argument,
improves the constant to `1/(4 n)` and adds an appendix on Cartesian products.
Each version has its own folder, with the paper (the PDF posted on the
preprint page and its TeX source), a short note on what the Lean development
verifies, and the Lean package:

| Version | Paper | Note on the formalization | Lean package | Statement to read |
|---|---|---|---|---|
| First | [PDF](v1/Cube_Wulff_stability.pdf), [TeX](v1/Cube_Wulff_stability.tex) | [PDF](v1/Cube_Wulff_stability_formal_verification.pdf), [TeX](v1/Cube_Wulff_stability_formal_verification.tex) | [`v1/lean/`](v1/lean), library `CubeWulff` | [`Challenge.lean`](v1/lean/Challenge.lean) |
| Second | [PDF](v2/Cube_Wulff_stability_v2.pdf), [TeX](v2/Cube_Wulff_stability_v2.tex) | [PDF](v2/Cube_Wulff_stability_v2_formal_verification.pdf), [TeX](v2/Cube_Wulff_stability_v2_formal_verification.tex) | [`v2/lean/`](v2/lean), library `CubeWulffV2` | [`Challenge.lean`](v2/lean/Challenge.lean) |

The two packages are built separately and neither imports the other. The
modules common to the two proofs were copied into `v2/lean` and adapted; see
[Relation to the first formalization](v2/lean/README.md#relation-to-the-first-formalization).

## What is formalized

Throughout, `Qₙ = (-1/2, 1/2)ⁿ` is the open unit cube,
`Pₙ(E) = ½ Σᵢ |Dᵢ χ_E|(ℝⁿ)` is the anisotropic perimeter with respect to the
cube, in distributional form, and `αₙ(E) = inf_z |E △ (z + Qₙ)|` is the
Fraenkel asymmetry. In the tables `n ≥ 2` and `E ⊂ ℝⁿ` is any set of unit
volume and finite perimeter.

### First version (`v1`)

| Result | Statement | Lean declaration |
|---|---|---|
| Theorem 1, lower bound | `Pₙ(E) − n ≥ αₙ(E)² / (72 n)` | `CubeWulffChallenge.mainLowerBound` |
| Theorem 1, sharpness | every admissible constant is at most `n / (8 ⌊n²/4⌋)` | `CubeWulffChallenge.mainSharpness` |
| Theorem 1 | both statements | `CubeWulffChallenge.theoremOne` |
| Theorem 2 | quantitative Brunn–Minkowski inequality with coefficient `1/(1152 n²)`, from the first input below | `CubeWulff.theoremTwo_of_coarea` |

### Second version (`v2`)

| Result | Statement | Lean declaration |
|---|---|---|
| Theorem 1, (4) | `Pₙ(E) − n ≥ αₙ(E)² / (4 n)` | `CubeWulffV2Challenge.mainLowerBound` |
| Theorem 1, (6) | `αₙ(E)² ≤ (2(n+1) + 4b(n−1)) (Pₙ(E) − n)` for every `b` with `(1 − e⁻ᵗ)² ≤ b t` for all `t > 0` | `CubeWulffV2Challenge.mainLowerBoundSharp` |
| Proposition 1, (8)–(9) | `αₙ(E) ≤ √(2nD) + 2nD` with `D = Pₙ(E) − n`, and its equivalent form | `CubeWulffV2Challenge.smallAsymmetry` |
| Theorem 1, sharpness | every admissible constant is at most `n / (8 ⌊n²/4⌋)` | `CubeWulffV2Challenge.mainSharpness` |
| Theorem 1 | (4), (6) and sharpness | `CubeWulffV2Challenge.theoremOne` |
| Theorem 2 | quantitative Brunn–Minkowski inequality with coefficient `1/(64 n²)`, from the first input below | `CubeWulffV2.theoremTwo_of_coarea` |
| Theorem 3 (Appendix A) | stability for Cartesian products of convex sets of dimension `d`; from the third input below for `d ≥ 2`, unconditional for `d = 1` | `CubeWulffV2.theoremThree`, `CubeWulffV2.theoremThree_one` |

The declarations in the `CubeWulffChallenge` and `CubeWulffV2Challenge`
namespaces are the ones stated in the two `Challenge.lean` files. The README
of each package maps every numbered theorem, lemma, proposition, remark and
equation of its version to Lean declarations and says what is outside the
formal scope.

### External inputs

Theorem 1 and Proposition 1 are proved without external input. Three results
from the literature enter other statements as explicit hypotheses in the Lean
signatures, never as axioms:

1. the cube case of Lemma 3 of Barchiesi and Julin
   ([arXiv:1608.07990](https://arxiv.org/abs/1608.07990)), a coarea inequality
   for parallel sets, used for Theorem 2 and its volume corollary in both
   versions;
2. the outer Minkowski-content identity for bounded Lipschitz open sets
   (Chambolle, Lisini and Lussardi,
   [arXiv:1203.5190](https://arxiv.org/abs/1203.5190)), used only for the
   pointwise converse in Remark 2 of the first version and Remark 4 of the
   second;
3. the quantitative Wulff inequality of Figalli, Maggi and Pratelli in
   dimension `d ≥ 2`, used for Theorem 3 of the second version.

The perimeter is defined by formula (2) of the paper, in dual distributional
form. Its identification with the reduced-boundary perimeter is background
and is not formalized.

## Checking the formalization

Install [elan](https://github.com/leanprover/elan), clone this repository and
run, for either package:

```sh
cd v2/lean                              # or: cd v1/lean
lake exe cache get                      # precompiled Mathlib
lake build
lake env lean CubeWulffV2/Audit.lean    # in v1: CubeWulff/Audit.lean
ruby scripts/check-manuscript-coverage.rb
```

Each package downloads its own copy of Mathlib, which takes several GB of
disk space. The last command compares the manifest `formalization.yaml`
with the TeX source of the paper in the folder above the package, then
checks every listed Lean declaration and the axioms it depends on.

To trust a result one needs to read only the corresponding `Challenge.lean`.
It imports nothing beyond Mathlib, defines the cube, the perimeter and the
asymmetry, and states the theorems with `sorry` in place of the proofs. These
are the only occurrences of `sorry` in the Lean sources. `Solution.lean`
restates the same definitions and proves each statement from the library.
`lake build` checks both files, and the audit file prints the axioms behind
the main declarations, which are `propext`, `Classical.choice` and
`Quot.sound` only.

On Linux with `bubblewrap` installed, `./scripts/verify-comparator.sh` runs
`lake comparator` on the pair. It checks that the declarations of
`Challenge.lean` and `Solution.lean` have the same types, that no further
axiom is used, and replays the proofs through the independent kernels shipped
with the toolchain. The workflow in `.github/workflows/ci.yml` runs the build,
the audit, the manuscript check and the comparator for both packages.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib `v4.35.0-rc2` (commit `0653561`), pinned in the
`lean-toolchain` and `lake-manifest.json` of each package. Mathlib is the only
direct dependency. `v1` has 127 Lean files and about 14,800 lines, `v2` has
125 files and about 17,800 lines.

## Repository layout

```text
v1/                                         first version
├── Cube_Wulff_stability.pdf                the paper
├── Cube_Wulff_stability.tex
├── Cube_Wulff_stability_formal_verification.pdf
├── Cube_Wulff_stability_formal_verification.tex
└── lean/                                   Lake package, library CubeWulff
v2/                                         second version
├── Cube_Wulff_stability_v2.pdf             the paper
├── Cube_Wulff_stability_v2.tex
├── Cube_Wulff_stability_v2_formal_verification.pdf
├── Cube_Wulff_stability_v2_formal_verification.tex
└── lean/                                   Lake package, library CubeWulffV2
.github/                                    continuous integration
```

The two PDF files of the paper are the ones posted on the preprint page.
Each note on the formalization says what the Lean development verifies and
which results from the literature it assumes. Each `lean/` package contains
`Challenge.lean`, `Solution.lean`, the library, `comparator.json`, the
metadata file `formalization.yaml`, checking scripts and its own
`README.md`. Its layout follows the submission format of the
[Palomar registry](https://palomar-registry.org/).

## Use of AI

The Lean code was written by AI agents, and Marco Barchiesi assessed both
formalizations.

- First version: ChatGPT 6.2 Astra with Sol subagents carried out the
  formalization. Claude Fable 5.2 then checked it.
- Second version: part of the proof is carried over from the first
  formalization. The new parts were formalized by Claude Fable 5.2
  orchestrating Claude Opus 5.5 subagents, and also Gemini 4 Carbon and
  Gemini 4 Argon subagents. ChatGPT 6.2 Astra then checked the
  formalization, and GPT 6.2 Sol agents reviewed it against the manuscript.

The `automation` and `review` sections of each `formalization.yaml` give the
details. The role of AI in the mathematics is described in the paper itself.
The correctness of the proofs is checked by the Lean kernel.

## License and attribution

The code is released under the Apache License 2.0; see [`LICENSE`](LICENSE)
and [`NOTICE`](NOTICE). The Prékopa–Leindler modules and the positive-volume
Brunn–Minkowski argument are adapted from
[EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean)
by Scott Armstrong, Tuomo Kuusi and Amélie Loher (Apache-2.0). The adapted
files say so in their headers.

## Citation

```bibtex
@misc{Barchiesi2026CubeWulff,
  author = {Barchiesi, Marco},
  title  = {Quantitative stability of the cube {W}ulff inequality with optimal dimensional dependence},
  year   = {2026},
  note   = {Preprint},
  url    = {https://cvgmt.sns.it/paper/8281/}
}
```

The same reference is in [`CITATION.cff`](CITATION.cff).
