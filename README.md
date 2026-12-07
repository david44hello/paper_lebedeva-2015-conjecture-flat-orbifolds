# Lebedeva's Conjecture for Flat Orbifolds up to Dimension 3, Abelian Point Groups, and Cocompact Reduction (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.03`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX source lives on `main` and at the links below).

## Paper

- **Article:** *Counting Singularities of Flat Orbifolds: Lebedeva's Conjecture Resolved up to Dimension 4 and for Abelian Point Groups*
  - Hexagon Math (Focused): https://hexagonmath.org/2612.00465
  - Zenodo (Focused, all versions): https://doi.org/10.5281/zenodo.24841896
  - Hexagon Math (Expanded): https://hexagonmath.org/2612.00464
  - Zenodo (Expanded, all versions): https://doi.org/10.5281/zenodo.24841887

## What is in this repository

- [lean/](lean/) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization with zero custom Lean axioms, zero `native_decide`, and zero proof holes in `lean/LebedevaOrbifolds/` or `lean/RegistrySolution.lean`:
  - **Palomar Registry 9-target unconditional challenge ([lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), `292` lines / `15.5` KiB, vs [lean/RegistrySolution.lean](lean/RegistrySolution.lean), [lean/comparator.json](lean/comparator.json)):** compares nine headline 100%-unconditional theorems proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero external mathematical hypotheses — cocompact reduction with Bieberbach--Zassenhaus discharged in Lean (`thm_2_1_cocompact`), universal mutual-preservation midpoint disjointness (`thm_2_3_midpoint_disjoint`), unconditional 0-dimensional bound $N(\Gamma) \le 2^n$ (`cor_zero_dim_le_two_pow`), normal-abelian sector restricted-sum bound (`cor_2_4_normal_abelian`, over classes whose linear image lies in a normal abelian subgroup) and full abelian point-group bound $W(\Gamma) \le 2^n$ (`cor_2_4_abelian`), unweighted $\mathbb{Q}$-reducible fibration existence and counting bound (`thm_2_6_fibration`, proved via the geometric quotient/preimage construction), minimal-dimension counterexample structure (`cor_1_3_minimal_counterexample`), computer-free 3D cubic counting bound $M(\Gamma) \le 7$ (`thm_2_11_dim3_cubic`, proved using the separately formalized 3D cubic point-group classification in `LebedevaOrbifolds/Proofs/CubicClassification.lean`), and the complete computer-free proof of Lebedeva's conjecture $M(\Gamma) \le 2^n$ for all discrete $\Gamma \le \mathrm{Isom}(\mathbb{E}^n)$ with $n \le 3$ (`thm_2_11_dim_le_3`).
  - **Companion 33-target full library (`lean/LebedevaOrbifolds/Paper/Statements.lean` and [comparator/](comparator/)):** includes the nine Comparator targets selected for this submission above, 20 additional unconditional theorems (Theorem 1.5 universal projection, Theorem 1.6(c) infinite $8k$-dimensional split $C_6$ subwreath bound $W \le 127^k < 2^{8k}$, Proposition 2.5 $I2_13$ overlap, Example 2.7 $P3_1$ obstruction, Proposition 3.4 nine-grid disproof, Lemmas 2.8–2.9, 1D exact classification, and the three Conjecture 4.3 lower-bound families), and 4 declarations explicitly parameterized by named `Prop` hypotheses for Lebedeva (2015, Thm. 1.5) box rigidity or the dual-implementation 5,019-type BBNWZ computer census in dimensions $2 \le n \le 4$ (logs in `lean/logs/`).
  - Includes the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map ([lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv)), audit notes ([lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md)), kernel axiom report ([lean/AUDIT.md](lean/AUDIT.md)), metadata ([lean/formalization.yaml](lean/formalization.yaml)), and verification script ([lean/scripts/check.sh](lean/scripts/check.sh)).
- [comparator/](comparator/) — companion 33-target `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 33 mapped declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
