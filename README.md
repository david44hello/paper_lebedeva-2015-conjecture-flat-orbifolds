# Counting Singularities of Flat Orbifolds: Lebedeva's Conjecture Resolved up to Dimension 4 and for Abelian Point Groups

Author: Dave Goel

## Paper (v2.01, December 6, 2026)

- **Focused edition (v2.01, 22 pages):** [P050_focused_v2.01_6097208f.pdf](P050_focused_v2.01_6097208f.pdf) (`MD5 6097208f158765e9097b811797c256e1`)
  - **Hexagon Math (Focused):** https://hexagonmath.org/2612.00465
  - **Zenodo (Focused, all versions):** https://doi.org/10.5281/zenodo.24841896
  - **Public LaTeX source (Focused, v2.01):** [focused/main.tex](focused/main.tex)
- **Expanded edition (v2.01, 26 pages):** [P050_expanded_v2.01_f5d60b63.pdf](P050_expanded_v2.01_f5d60b63.pdf) (`MD5 f5d60b63efaa2109711885a19c675a80`)
  - **Hexagon Math (Expanded):** https://hexagonmath.org/2612.00464
  - **Zenodo (Expanded, all versions):** https://doi.org/10.5281/zenodo.24841887
  - **Public LaTeX source (Expanded, v2.01):** [expanded/main.tex](expanded/main.tex)

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-07-000010` v1, automated review: no problems identified):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000010&version=1
  - Registers the nine headline unconditional theorems — cocompact reduction with Bieberbach--Zassenhaus discharged in Lean (`thm_2_1_cocompact`), universal mutual-preservation midpoint disjointness (`thm_2_3_midpoint_disjoint`), unconditional 0-dimensional bound $N(\Gamma) \le 2^n$ (`cor_zero_dim_le_two_pow`), normal-abelian sector restricted-sum bound (`cor_2_4_normal_abelian`) and full abelian point-group bound $W(\Gamma) \le 2^n$ (`cor_2_4_abelian`), unweighted $\mathbb{Q}$-reducible fibration existence and counting bound (`thm_2_6_fibration`), minimal-dimension counterexample structure (`cor_1_3_minimal_counterexample`), computer-free 3D cubic counting bound $M(\Gamma) \le 7$ (`thm_2_11_dim3_cubic`), and the complete computer-free proof of Lebedeva's conjecture $M(\Gamma) \le 2^n$ for all discrete $\Gamma \le \mathrm{Isom}(\mathbb{E}^n)$ with $n \le 3$ (`thm_2_11_dim_le_3`) — proved in Lean 4.35.0 (`module` mode) from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `native_decide`, and zero `sorry` in `lean/LebedevaOrbifolds/` and `lean/RegistrySolution.lean`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `LebedevaOrbifolds`, Mathlib `v4.35.0`; tagged [`v2.00`](https://github.com/david44hello/paper_lebedeva-2015-conjecture-flat-orbifolds/tree/v2.00/lean)): all 33 mapped declarations (29 unconditional plus 4 declarations explicitly parameterized by named `Prop` hypotheses for Lebedeva 2015 Thm. 1.5 box rigidity or the dual-implementation 5,019-type BBNWZ computer census in dimensions $2 \le n \le 4$), Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — standalone 33-target full-library `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)), configuration ([comparator/comparator.json](comparator/comparator.json)), and instructions. See [comparator/README.md](comparator/README.md).

## What is in this repository

- `P050_focused_v2.01_6097208f.pdf` and `focused/` — frozen PDF and public LaTeX source for the focused edition (`v2.01`).
- `P050_expanded_v2.01_f5d60b63.pdf` and `expanded/` — frozen PDF and public LaTeX source for the expanded edition (`v2.01`).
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

- **Paper PDFs and LaTeX source (`P050_focused_v2.01_6097208f.pdf`, `P050_expanded_v2.01_f5d60b63.pdf`, `focused/`, `expanded/`):** Copyright (C) Dave Goel 2026--now. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
