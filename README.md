# Counting Singularities of Flat Orbifolds: Lebedeva's Conjecture Resolved up to Dimension 4 and for Abelian Point Groups

Author: Dave Goel

## Paper (v1.01)

- **Focused edition (v1.01, 22 pages):** [P050_focused_v1.01_33eef8e1.pdf](P050_focused_v1.01_33eef8e1.pdf) (`MD5 33eef8e172263eb6578f56a629a9e77c`)
  - **Hexagon Math (Focused):** https://hexagonmath.org/2612.00465
  - **Zenodo (Focused, all versions):** https://doi.org/10.5281/zenodo.24841896
  - **Public LaTeX source (Focused):** [focused/main.tex](focused/main.tex)
- **Expanded edition (v1.01, 25 pages):** [P050_expanded_v1.01_470a7c1f.pdf](P050_expanded_v1.01_470a7c1f.pdf) (`MD5 470a7c1f2a9546bc6896e420842cb2b1`)
  - **Hexagon Math (Expanded):** https://hexagonmath.org/2612.00464
  - **Zenodo (Expanded, all versions):** https://doi.org/10.5281/zenodo.24841887
  - **Public LaTeX source (Expanded):** [expanded/main.tex](expanded/main.tex)

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-07-000010` v1, automated review: no problems identified):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000010&version=1
  - Registers the nine headline unconditional theorems — cocompact reduction with Bieberbach--Zassenhaus discharged in Lean (`thm_2_1_cocompact`), universal mutual-preservation midpoint disjointness (`thm_2_3_midpoint_disjoint`), unconditional 0-dimensional bound $N(\Gamma) \le 2^n$ (`cor_zero_dim_le_two_pow`), normal-abelian sector restricted-sum bound (`cor_2_4_normal_abelian`) and full abelian point-group bound $W(\Gamma) \le 2^n$ (`cor_2_4_abelian`), unweighted $\mathbb{Q}$-reducible fibration existence and counting bound (`thm_2_6_fibration`), minimal-dimension counterexample structure (`cor_1_3_minimal_counterexample`), computer-free 3D cubic counting bound $M(\Gamma) \le 7$ (`thm_2_11_dim3_cubic`), and the complete computer-free proof of Lebedeva's conjecture $M(\Gamma) \le 2^n$ for all discrete $\Gamma \le \mathrm{Isom}(\mathbb{E}^n)$ with $n \le 3$ (`thm_2_11_dim_le_3`) — proved in Lean 4.35.0 (`module` mode) from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `native_decide`, and zero `sorry` in `lean/LebedevaOrbifolds/` and `lean/RegistrySolution.lean`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `LebedevaOrbifolds`, Mathlib `v4.35.0`): all 33 mapped declarations (29 unconditional plus 4 declarations explicitly parameterized by named `Prop` hypotheses for Lebedeva 2015 Thm. 1.5 box rigidity or the dual-implementation 5,019-type BBNWZ computer census in dimensions $2 \le n \le 4$), Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — standalone 33-target full-library `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)), configuration ([comparator/comparator.json](comparator/comparator.json)), and instructions. See [comparator/README.md](comparator/README.md).

## What is in this repository

- `P050_focused_v1.01_33eef8e1.pdf` and `focused/` — frozen PDF and public LaTeX source for the focused edition.
- `P050_expanded_v1.01_470a7c1f.pdf` and `expanded/` — frozen PDF and public LaTeX source for the expanded edition.
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair, and verification scripts.
- `comparator/` — full 33-target `lake comparator` challenge and configuration.

## How to verify

Install elan, Git, Bash, and Python 3. From `lean/` run:

```sh
cd lean
bash scripts/check.sh
```

On success the last line reads:

```text
PASS Build, source scan and mapped declaration audit.
```

## Building the PDFs

```bash
cd focused && pdflatex main.tex && pdflatex main.tex
cd ../expanded && pdflatex main.tex && pdflatex main.tex
```

## Licensing

- **Paper PDFs and LaTeX source (`P050_focused_v1.01_33eef8e1.pdf`, `P050_expanded_v1.01_470a7c1f.pdf`, `focused/`, `expanded/`):** Copyright (C) Dave Goel 2026--now. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
