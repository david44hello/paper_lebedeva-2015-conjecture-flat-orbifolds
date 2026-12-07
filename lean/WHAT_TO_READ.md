# What to read

This guide explains where the Lean 4 statements and definitions live, what is proved unconditionally versus conditionally on explicit external `Prop` hypotheses, and how to reproduce all automated checks.

## Palomar Registry scope (9 headline unconditional targets)

The self-contained, Mathlib-only Palomar challenge [`RegistryChallenge.lean`](RegistryChallenge.lean) (`292` lines / `15.5` KiB, namespace `LebedevaOrbifoldsRegistry`, configured in [`comparator.json`](comparator.json)) compares strictly nine headline 100%-unconditional theorems against [`RegistrySolution.lean`](RegistrySolution.lean), with zero external `Prop` hypotheses and zero custom Lean axioms: `thm_2_1_cocompact` (Bieberbach--Zassenhaus & cocompact reduction), `thm_2_3_midpoint_disjoint` (mutual-preservation midpoint packing), `cor_zero_dim_le_two_pow` ($N(\Gamma) \le 2^n$), `cor_2_4_normal_abelian` (restricted weighted sum $\le 2^n$ over classes whose linear image lies in a normal abelian subgroup), `cor_2_4_abelian` (full-group bound $W(\Gamma) \le 2^n$ when the entire point group is abelian), `thm_2_6_fibration` (existence of base and fiber crystallographic groups with surjective point-group quotients and counting bounds $M(\Gamma) \le \sum_\alpha M(\Gamma_{f,\alpha}) \le M(\Gamma_B)\cdot B$, proved via the geometric quotient/preimage fibration construction), `cor_1_3_minimal_counterexample` (minimal counterexample structure), `thm_2_11_dim3_cubic` (finiteness and $M(\Gamma) \le 7$ for $\mathbb{Q}$-irreducible 3D cocompact crystallographic groups, proved via the separately formalized 3D cubic point-group classification in `Proofs/CubicClassification.lean`), and `thm_2_11_dim_le_3` (complete computer-free proof of $M(\Gamma) \le 2^n$ for all discrete $\Gamma \le \mathrm{Isom}(\mathbb{E}^n)$ with $n \le 3$).

## Where the full 33-target library statements live

- **Definitions (`LebedevaOrbifolds/Defs/`):**
  - [`Defs/Basic.lean`](LebedevaOrbifolds/Defs/Basic.lean) — Euclidean isometries `EucIsom n`, discrete and cocompact crystallographic groups (`IsDiscreteIsomGroup`, `IsCocompactCryst`), translation lattice `transLattice`, point group `pointGroup`, maximal finite subgroups and conjugacy classes `MaxFiniteClasses`, invariants `M Γ`, `N Γ`, `Mpos Γ`, `W Γ`, `Q`-irreducibility (`IsQIrreducible`), and rational commutant dimension `commutantDim`.
  - [`Defs/Midpoint.lean`](LebedevaOrbifolds/Defs/Midpoint.lean) — fixed-flat lifts, midpoint regions `tildeW` / `tildeWFlat`, the mutual-preservation condition (`MutuallyPreserves`), and the concrete $I2_1 3$ group construction (`i213Group`).
  - [`Defs/Constructions.lean`](LebedevaOrbifolds/Defs/Constructions.lean) — concrete Euclidean constructions for $P3_1$ over $p3$, the split $8k$-dimensional $C_6$ subwreath family, the 8-dimensional $C_3 \wr A_4$ nine-grid group, and the three Conjecture 4.3 lower-bound families.
  - [`Defs/TorusAndDescent.lean`](LebedevaOrbifolds/Defs/TorusAndDescent.lean) — flat torus $T = \mathbb{R}^n / L$, minimal fixed subtori, component counts $c(g)$, universal projection setup, normalizer descent, and block-stabilizer split reduction definitions.
  - [`Defs/ExternalHyps.lean`](LebedevaOrbifolds/Defs/ExternalHyps.lean) — standard 3D cubic point groups (`cubicA4`, `cubicOh`) and named `Prop` interfaces (`BieberbachZassenhausProp` and `CubicPointGroupClassProp`, both now proved unconditionally in `Proofs/BieberbachZassenhaus.lean` and `Proofs/CubicClassification.lean`; plus `LebedevaBoxRigidityProp` and `BBNWZCensusDim2to4Prop`, used as explicit `Prop` hypotheses on 4 of the 33 theorems). None is declared as an axiom.
- **Paper theorem statements (`LebedevaOrbifolds/Paper/Statements.lean`):**
  - All 33 mapped claims `C01`–`C33` live in namespace `LebedevaOrbifolds.Paper`, matching [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) and [`../comparator/Challenge.lean`](../comparator/Challenge.lean).
- **Proofs (`LebedevaOrbifolds/Proofs/`):**
  - Twenty-three modular proof files (`Basics.lean`, `MidpointCore.lean`, `BieberbachZassenhaus.lean`, `CocompactReduction.lean`, `Fibration.lean`, `I213Overlap.lean`, `P31Obstruction.lean`, `C6SubwreathCore.lean`, `C6Subwreath.lean`, `C6SubwreathMain.lean`, `NineGrid.lean`, `LaneBHelpers.lean`, `Conj43Families.lean`, `TorusAndCliff.lean`, `CyclotomicBound.lean`, `Projection.lean`, `NormalizerDescent.lean`, `SplitReduction.lean`, `CubicClassification.lean`, `CubicLattice.lean`, `CubicSubgroups.lean`, `CubicTorusBounds.lean`, `Dim3Cubic.lean`).

## What is proved unconditionally from Lean's three standard axioms (29 of 33 declarations)

The following 29 mapped declarations take no external `Prop` hypotheses at all:

1. **Basic invariants, cocompact reduction, and 1D classification (4 declarations):**
   - `basic_M_eq_N_add_Mpos` (`C01`), `example_zn_MW` (`C03`), `thm_2_1_cocompact` (`C04`, discharging the Bieberbach--Zassenhaus theorem unconditionally in `BieberbachZassenhaus.lean`), and `thm_1_4_dim1_exact` (`C24`).
2. **Midpoint packing, 0-dimensional bound, and abelian point groups (7 declarations):**
   - `distinct_lifts_disjoint` (`C06`), `lem_2_2_midpoint_vol_floor` (`C07`), `thm_2_3_midpoint_disjoint` (`C08`), `cor_zero_dim_le_two_pow` (`C09`, proving $N(\Gamma) \le 2^n$ unconditionally for cocompact crystallographic groups directly from Theorem 2.3), `cor_2_4_normal_abelian` (`C10`), `cor_2_4_abelian` (`C11`), and `cor_2_4_signed_monomial` (`C12`).
3. **Unweighted $\mathbb{Q}$-reducible fibration, minimal-counterexample structure, and sharp obstructions (5 declarations):**
   - `prop_2_5_i213_overlap` (`C13`), `thm_2_6_fibration` (`C14`), `ex_2_7_p31_obstruction` (`C15`), `cor_1_3_minimal_counterexample` (`C21`), and `prop_3_4_nine_grid_disproof` (`C30`).
4. **Torus subtori, cyclotomic bounds, dimensional intersection, and universal projection (5 declarations):**
   - `lem_2_8_torus_bijection` (`C16`), `lem_2_8_cyclotomic_bound` (`C17`), `lem_2_8_fpf_normalizer` (`C18`), `lem_2_9_dim_obs` (`C19`), and `thm_2_12_projection` (`C26`).
5. **Complete computer-free resolution of Lebedeva's conjecture for $n \le 3$ (2 declarations):**
   - `thm_2_11_dim3_cubic` (`C22`) — proves finiteness and the counting bound $M(\Gamma) \le 7$ for $\mathbb{Q}$-irreducible 3D cocompact crystallographic groups unconditionally in Lean, using the separately formalized 3D cubic point-group classification ($A_4 \le U G U^{-1} \le O_h$ in `CubicClassification.lean`), Bravais lattice classification ($L \in \{L_P, L_I, L_F\}$ up to scaling in `CubicLattice.lean`), and five-group torus bounds as supporting Lean theorems.
   - `thm_2_11_dim_le_3` (`C23`) — combines `C04`, `C14`, `C19`, `C22`, and `C24` to prove $M(\Gamma) \le 2^n$ unconditionally for every discrete $\Gamma \le \mathrm{Isom}(\mathbb{E}^n)$ with $n \le 3$.
6. **Inductive descent, split reduction, and infinite split $C_6$ subwreath family (3 declarations):**
   - `prop_3_1_normalizer_descent` (`C27`), `thm_3_2_split_reduction` (`C28`), and `thm_3_3_c6_subwreath_127k` (`C29`, unconditional $W(\Gamma) \le 127^k < 2^{8k}$ across all dimensions $8k$, $k \ge 1$).
   - Note: `prop_3_1_normalizer_descent` and part (3) of `thm_3_2_split_reduction` take the inductive hypothesis $\mathrm{IH}_W(< n)$ exactly as stated in the paper.
7. **Conjecture 4.3 explicit lower-bound families (3 declarations):**
   - `conj_4_3_monomial_lower` (`C31`), `conj_4_3_cyclotomic_lower` (`C32`), and `conj_4_3_steinberg_lower` (`C33`).
   - Note: `C32` and `C33` prove the explicit group/lattice constructions and lower bounds $W \ge N \ge 2^n / (2n+2)$ and $W \ge N \ge 2^{n+1} / (n(n^2-1))$; the prose primitivity adjectives ($\mathbb{Q}$-primitive / $\mathbb{C}$-primitive) are noted in `CLAIM_MAP.tsv`.

## What is proved given an explicit external `Prop` hypothesis (4 of 33 declarations)

Only 4 of the 33 declarations take an explicit named `Prop` hypothesis from [`Defs/ExternalHyps.lean`](LebedevaOrbifolds/Defs/ExternalHyps.lean) (see [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for full bibliographic references):

- `basic_equality_rigidity` (`C02`) — proves $d_F = 0$ unconditionally and $G \le C_2^n$ given `LebedevaBoxRigidityProp`.
- `thm_2_10_endo_cliff` (`C20`) — proves $e \mid n$, $e \mid d_F$, $d_F \le \max(0, n - 2e)$, and $e \ge n/2 \Rightarrow W = M = N \le 2^n$ unconditionally, and the strict inequality $N \le 2^n - 1$ for $n \ge 2$ given `LebedevaBoxRigidityProp`.
- `thm_1_1_cocompact_n_le_5` (`C05`) and `thm_1_4_lowdim_n_le_4` (`C25`) — given `BBNWZCensusDim2to4Prop`.

The exact BBNWZ census histograms in Table 2 ($2 \le n \le 4$: 17/219/4,783 affine types, 0/5,019 mismatches between the independent Python HNF/SNF and GAP/CrystCat implementations) are archived in [`logs/bbnwz_census_comparison.json`](logs/bbnwz_census_comparison.json) and [`logs/bbnwz_summary.json`](logs/bbnwz_summary.json) and recorded as `CHECKED BY COMPUTER` in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv).

## Kernel-checked `decide` usage and imported Mathlib foundations

- **Kernel-checked finite arithmetic (`decide`):** The proof library uses `250` calls to Lean's kernel-checked `decide` tactic (primarily for finite `ZMod 2`, `ZMod 3`, `Fin`, and 48-element `O_h` group-table checks in `C6SubwreathCore.lean`, `NineGrid.lean`, `CubicLattice.lean`, and `CubicSubgroups.lean`) and `0` calls to `native_decide` or `decide +native`. Every `decide` step is verified directly inside the Lean kernel and re-checked across the pre-submission export replay invocations below (separately from Palomar's own recorded verification using Lean's kernel, `con-ron`, and `nanoda`).
- **Key imported Mathlib `v4.35.0` foundations:** Euclidean structure and orthogonal projections (`EuclideanSpace`), the Mazur--Ulam decomposition of Euclidean isometries (`IsometryEquiv.toRealLinearIsometryEquiv`), Lebesgue/Haar measure scaling under linear maps (`MeasureTheory.Measure.addHaar_image_linearMap`), cyclotomic polynomials (`Polynomial.cyclotomic`), and flat torus quotients (`QuotientAddGroup`).

## How the release is checked

1. **Full build, source hygiene scan, and kernel axiom audit:**
   ```sh
   bash scripts/check.sh
   ```
   Verified from an empty `.lake/build`: all 29 Lean modules (`3,396` Lake jobs) build with 0 errors and 0 warnings (peak RSS 4.85 GB), and all 33 mapped declarations in `LebedevaOrbifolds.Paper.*` depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), matching [`AUDIT.md`](AUDIT.md).
2. **Independent statement comparison (`lake comparator`):** see [`../comparator/README.md`](../comparator/README.md).
   Verified across all 33 theorems in three positive modes — standard (`Lean` default kernel), `--paranoid` (`Lean` paranoid, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, `Lean` default), and external `nanoda 0.4.32` — together with a negative-control test confirming that a mutated theorem conclusion in `Challenge.lean` is rejected (`exit 1`).
3. **Pre-submission multi-invocation export replay (separate from Palomar's recorded Lean, `con-ron`, and `nanoda` verification):**
   ```sh
   bash scripts/kernel_replay.sh
   ```
   Verified across all 29 modules (`leanchecker` `.olean` replay) and a single `leanexport` (`58,456` declaration records, all `1,455` requested safe names covered, `missing = 0`, axioms strictly `propext`, `Quot.sound`, `Classical.choice`) accepted across six pre-submission replay invocations exercising five kernel implementations — standard `leanchecker --from-export` and paranoid `leanchecker-paranoid --from-export` (both invoking Lean's default kernel), `lean4lean --import`, bundled `nanoda`, `con-leche --verified`, and `con-ron --verified` — as well as standalone `nanoda 0.4.32` (`60,544` declarations checked with no typechecker errors).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
