# Statement comparison with `lake comparator`

This directory holds the standalone statement challenge (`Challenge.lean`), the comparison configuration (`comparator.json`), and the Lake configuration (`lakefile.toml`) for comparing all 33 mapped theorem statements of `LebedevaOrbifolds.Paper` against the proof library using `lake comparator`.

`Challenge.lean` imports only the five definition modules (`LebedevaOrbifolds.Defs.Basic`, `LebedevaOrbifolds.Defs.ExternalHyps`, `LebedevaOrbifolds.Defs.Midpoint`, `LebedevaOrbifolds.Defs.Constructions`, and `LebedevaOrbifolds.Defs.TorusAndDescent`) together with two targeted Mathlib modules (`Mathlib.MeasureTheory.Measure.Lebesgue.Basic` and `Mathlib.Data.Nat.Prime.Basic`), and leaves all 33 theorem proofs open (`sorry`). No proof module from `LebedevaOrbifolds/Proofs/` is imported. The configuration `comparator.json` permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition, `lean/RegistryChallenge.lean` (`278` lines / `14.5` KiB), `lean/RegistrySolution.lean`, and `lean/comparator.json` provide a completely self-contained, Mathlib-only Palomar Registry challenge and solution comparing strictly nine headline 100%-unconditional theorems (`thm_2_1_cocompact`, `thm_2_3_midpoint_disjoint`, `cor_zero_dim_le_two_pow`, `cor_2_4_normal_abelian`, `cor_2_4_abelian`, `thm_2_6_fibration`, `cor_1_3_minimal_counterexample`, `thm_2_11_dim3_cubic`, `thm_2_11_dim_le_3`), with zero external `Prop` hypotheses.

## Standard and paranoid runs

From the repository root on Linux with `lake`, `comparator`, and `bwrap` installed:

```sh
project=$(mktemp -d)
cp -R lean/LebedevaOrbifolds lean/LebedevaOrbifolds.lean lean/lean-toolchain lean/lake-manifest.json "$project/"
cp comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$project/"
(
  set -e
  cd "$project"
  lake comparator --config=comparator.json
  lake comparator --config=comparator.json --paranoid
)
```

## Selecting `nanoda 0.4.32`

To run the comparison with an external `nanoda 0.4.32` binary in place of the bundled kernel, add an `external_kernels` entry to a copy of `comparator.json` with `enable_nanoda` omitted or set to `false`:

```json
{
  "external_kernels": {
    "nanoda": ["/path/to/nanoda_bin"]
  }
}
```

Then run `lake comparator --config=<config>.json` and `lake comparator --config=<config>.json --paranoid` against that configuration file.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
