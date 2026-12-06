# Kernel axiom audit

Lean reported dependencies for 33 distinct declarations in 33 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `LebedevaOrbifolds.Paper.basic_M_eq_N_add_Mpos` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.basic_equality_rigidity` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.conj_4_3_cyclotomic_lower` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.conj_4_3_monomial_lower` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.conj_4_3_steinberg_lower` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.cor_1_3_minimal_counterexample` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.cor_2_4_abelian` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.cor_2_4_normal_abelian` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.cor_2_4_signed_monomial` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.cor_zero_dim_le_two_pow` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.distinct_lifts_disjoint` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.ex_2_7_p31_obstruction` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.example_zn_MW` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.lem_2_2_midpoint_vol_floor` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.lem_2_8_cyclotomic_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.lem_2_8_fpf_normalizer` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.lem_2_8_torus_bijection` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.lem_2_9_dim_obs` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.prop_2_5_i213_overlap` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.prop_3_1_normalizer_descent` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.prop_3_4_nine_grid_disproof` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_1_1_cocompact_n_le_5` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_1_4_dim1_exact` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_1_4_lowdim_n_le_4` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_2_10_endo_cliff` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_2_11_dim3_cubic` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_2_11_dim_le_3` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_2_12_projection` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_2_1_cocompact` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_2_3_midpoint_disjoint` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_2_6_fibration` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_3_2_split_reduction` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `LebedevaOrbifolds.Paper.thm_3_3_c6_subwreath_127k` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
