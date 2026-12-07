# Audit notes

Technical notes accompanying [`AUDIT.md`](AUDIT.md) and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the Lean 4 formalization of *Counting Singularities of Flat Orbifolds: Lebedeva's Conjecture Resolved up to Dimension 4 and for Abelian Point Groups*.

## Paper reference

- **Target manuscript:** Focused edition (`v1.01`, MD5 `965b39f9fa6bbe6a09f8b61dda997b0e`, 602 lines).
- **Lean toolchain & Mathlib pin:** Lean `v4.35.0` and Mathlib `v4.35.0` (exact dependency revisions pinned in [`lake-manifest.json`](lake-manifest.json)).

## Exact scope partition (9 Comparator targets selected for this submission + 33 mapped library declarations)

Every audited proof declaration in `lean/LebedevaOrbifolds/` and `lean/RegistrySolution.lean` depends solely on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom Lean `axiom` declarations and zero `sorry`/`admit`; `lean/RegistryChallenge.lean` serves solely as statement-side Comparator scaffolding containing 9 deliberate `sorry` placeholders for the compared targets, and there are zero bare `import Mathlib` lines across the entire `lean/` tree. All Lean files compile in Palomar `module` mode with `autoImplicit = false`.

- **Palomar Registry (`lean/RegistryChallenge.lean` vs `lean/RegistrySolution.lean`, `lean/comparator.json`, 9 targets, `292` lines / `15.5` KiB):** compares strictly the nine headline 100%-unconditional theorems (`thm_2_1_cocompact`, `thm_2_3_midpoint_disjoint`, `cor_zero_dim_le_two_pow`, `cor_2_4_normal_abelian`, `cor_2_4_abelian`, `thm_2_6_fibration`, `cor_1_3_minimal_counterexample`, `thm_2_11_dim3_cubic`, `thm_2_11_dim_le_3`), with zero external `Prop` hypotheses. Note on statement precision: `cor_2_4_normal_abelian` bounds the restricted weighted sum over classes whose linear image lies in `Nsub`, while `cor_2_4_abelian` bounds the full weight `W(Γ) ≤ 2^n` for abelian point groups; `thm_2_6_fibration` asserts the existence of base and fiber crystallographic groups of dimensions `n - n₁` and `n₁` with surjective point-group quotients and counting bounds `M(Γ) ≤ ∑_α M(Γ_f α) ≤ M(Γ_B) · B` (proved via the geometric quotient/preimage fibration construction); and `thm_2_11_dim3_cubic` asserts finiteness and `M(Γ) ≤ 7` for `ℚ`-irreducible 3D cocompact crystallographic groups (proved via the separately formalized 3D cubic point-group classification in `Proofs/CubicClassification.lean`).

1. **Unconditional declarations (29 / 33):**
   - `C01`, `C03`, `C04`, `C06`–`C19`, `C21`–`C24`, `C26`–`C33`.
   - Zero external mathematical hypotheses. In particular:
     - The Bieberbach--Zassenhaus theorem (`BieberbachZassenhausProp`, Wolf 2011 / Abels 1999) is proved unconditionally in `Proofs/BieberbachZassenhaus.lean` via Zassenhaus commutator contraction, orthogonal commutator descent, simultaneous unitary diagonalization, and closed additive subgroups of $\mathbb{R}^n$, making `C04` (`thm_2_1_cocompact`), `C21` (`cor_1_3_minimal_counterexample`), and `C23` (`thm_2_11_dim_le_3`) completely free of this hypothesis.
     - The 3D cubic crystallographic point-group classification (`CubicPointGroupClassProp`, BBNWZ 1978 / Szczepański 2012) is proved unconditionally in `Proofs/CubicClassification.lean` via 3D rotation structure, the crystallographic trace restriction, and Klein--Burnside sphere-pole counting, and the 3D cubic $M_0 \le 7$ bound is proved directly in `Proofs/Dim3Cubic.lean` without invoking Lebedeva (2015) Theorem 1.5, making both `C22` (`thm_2_11_dim3_cubic`) and the complete computer-free $n \le 3$ theorem `C23` (`thm_2_11_dim_le_3`) 100% unconditional.
     - `C09` (`cor_zero_dim_le_two_pow`, $N(\Gamma) \le 2^n$ for cocompact crystallographic groups) is proved directly from `C08` (`thm_2_3_midpoint_disjoint`), and the 3D cubic Bravais lattice classification ($L_P, L_I, L_F$) and 1D crystallographic classification (`C24`) are proved directly in Lean.
   - `C27` (`prop_3_1_normalizer_descent`) and part (3) of `C28` (`thm_3_2_split_reduction`) carry the paper's stated inductive hypothesis $\mathrm{IH}_W(< n)$.
   - `C32` and `C33` prove the explicit lower bounds for the cyclotomic and Steinberg families in Conjecture 4.3; the prose primitivity adjectives ($\mathbb{Q}$-primitive / $\mathbb{C}$-primitive) are noted as unformalized in `CLAIM_MAP.tsv`.
2. **Declarations parametrized on an explicit external `Prop` hypothesis (4 / 33, `PROVED GIVEN`):**
   - `C02` (`basic_equality_rigidity`): `LebedevaBoxRigidityProp` (only for the $G \le C_2^n$ conclusion; $d_F = 0$ is unconditional).
   - `C20` (`thm_2_10_endo_cliff`): `LebedevaBoxRigidityProp` (only for the strict $N \le 2^n - 1$ clause when $n \ge 2$; all other clauses are unconditional).
   - `C05` (`thm_1_1_cocompact_n_le_5`) and `C25` (`thm_1_4_lowdim_n_le_4`): `BBNWZCensusDim2to4Prop`.

## External published input and computer census

Only two external `Prop` hypotheses remain on any mapped declaration in `Paper/Statements.lean`:

- **`LebedevaBoxRigidityProp` [refereed]:** N. Lebedeva, *Alexandrov spaces with maximal number of extremal points*, Geom. Topol. **19** (2015), 1493–1521, Theorem 1.5 (specialized to cocompact crystallographic groups: $N(\Gamma) = 2^n \implies \forall g \in G,\, g^2 = 1$). Used only in `C02` (`basic_equality_rigidity`, $G \le C_2^n$ clause) and `C20` (`thm_2_10_endo_cliff`, strict $N \le 2^n - 1$ clause for $n \ge 2$).
- **`BBNWZCensusDim2to4Prop` [CHECKED BY COMPUTER]:** Exact rational-arithmetic enumeration across all 5,019 BBNWZ affine crystallographic space-group types in $2 \le n \le 4$ (17 in 2D, 219 in 3D, 4,783 in 4D; classification from H. Brown, R. Bülow, J. Neubüser, H. Wondratschek, and H. Zassenhaus, *Crystallographic Groups of Four-Dimensional Space*, Wiley, 1978, and E. C. Dade, *The maximal finite groups of $4 \times 4$ integral matrices*, Illinois J. Math. **9** (1965), 99–122, both refereed), independently verified by Python HNF/SNF subtorus stratification and GAP/CrystCat Wyckoff-position orbit enumeration with 0 mismatches across 5,019/5,019 affine types. Full logs are archived in [`logs/bbnwz_census_comparison.json`](logs/bbnwz_census_comparison.json) and [`logs/bbnwz_summary.json`](logs/bbnwz_summary.json).

## Non-counted rows in `CLAIM_MAP.tsv`

- `NC01`: Section 4 open conjectures (Conjectures 4.1, 4.2, 4.3; the three concrete lower-bound constructions stated inside Conjecture 4.3 are formally proved as `C31`–`C33`).
- `NC02`: Section 2.6 Table 2 exact histograms for $2 \le n \le 4$ (`CHECKED BY COMPUTER`, backed by `lean/logs/bbnwz_census_comparison.json` and `lean/logs/bbnwz_summary.json`; the $n = 1$ row is formally proved in Lean as `C24`).

## Kernel-checked finite decision procedures and imported Mathlib foundations

All finite checks inside the Lean proofs use Lean's kernel-checked `decide` (`250` calls across `LebedevaOrbifolds/`, `0` calls to `native_decide` or `decide +native`), so every reduction is re-checked by Lean's kernel and across all six pre-submission export replay invocations (`leanchecker --from-export` standard and `leanchecker-paranoid --from-export` paranoid runs of Lean's default kernel, plus `lean4lean`, `nanoda`, `con-leche`, and `con-ron`), separately from Palomar's own recorded Lean, `con-ron`, and `nanoda` verification. See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the summary of imported Mathlib `v4.35.0` foundations (Mazur--Ulam `toRealLinearIsometryEquiv`, Lebesgue/Haar scaling, `Polynomial.cyclotomic`, `EuclideanSpace`, and `QuotientAddGroup`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
