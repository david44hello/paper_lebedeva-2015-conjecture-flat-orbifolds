# Counting Singularities of Flat Orbifolds: Lebedeva's Conjecture Resolved up to Dimension 4 and for Abelian Point Groups

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_lebedeva-2015-conjecture-flat-orbifolds).

This directory provides a Lean 4 (`v4.35.0`, `module` mode) formalization with zero custom Lean axioms, zero `native_decide`, and zero proof holes in `lean/LebedevaOrbifolds/` or `lean/RegistrySolution.lean`. Every mapped declaration depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Palomar Registry (`RegistryChallenge.lean` vs `RegistrySolution.lean`, `comparator.json`, 9 targets):** compares nine headline 100%-unconditional theorems (`thm_2_1_cocompact`, `thm_2_3_midpoint_disjoint`, `cor_zero_dim_le_two_pow`, `cor_2_4_normal_abelian`, `cor_2_4_abelian`, `thm_2_6_fibration`, `cor_1_3_minimal_counterexample`, `thm_2_11_dim3_cubic`, `thm_2_11_dim_le_3`) in a self-contained Mathlib-only challenge (`292` lines / `15.5` KiB) with zero external mathematical hypotheses.
- **29 of 33 mapped library declarations** are proved unconditionally without any external mathematical hypotheses — including the nine Comparator targets selected for this submission above plus 20 companion unconditional claims in `LebedevaOrbifolds/Paper/Statements.lean`.
- **4 of 33 mapped declarations** prove the remaining theorems given an explicit named `Prop` hypothesis (`LebedevaOrbifolds/Defs/ExternalHyps.lean`): either Lebedeva (2015) Theorem 1.5 box rigidity (`LebedevaBoxRigidityProp`, on `basic_equality_rigidity` and the strict $n \ge 2$ clause of `thm_2_10_endo_cliff`) or the dual-implementation exact BBNWZ computer census across all 5,019 affine crystallographic space-group types in $2 \le n \le 4$ (`BBNWZCensusDim2to4Prop`, on `thm_1_1_cocompact_n_le_5` and `thm_1_4_lowdim_n_le_4`, archived in `logs/bbnwz_census_comparison.json` and `logs/bbnwz_summary.json`).

The [guide](WHAT_TO_READ.md) documents the exact scope of every mapped statement, every external hypothesis, the archived BBNWZ census logs, and the verification commands.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
