# Counting Singularities of Flat Orbifolds: Lebedeva's Conjecture Resolved up to Dimension 4 and for Abelian Point Groups

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Paper (Focused `v3`, December 20, 2026; Expanded `v2.01`)

- **Focused edition (`v3`, 22 pages; wording update, mathematics and Lean source unchanged from `v2.01`):** [P050_focused_v3.pdf](P050_focused_v3.pdf) (`MD5 49e064ca3ad0719fb1ee378ee0146a2a`)
  - **Hexagon Math (Focused):** https://hexagonmath.org/2612.00465
  - **Zenodo (`v3`):** https://doi.org/10.5281/zenodo.25455361 · **Zenodo (Focused, all versions):** https://doi.org/10.5281/zenodo.24841896
  - **Public LaTeX source (Focused, `v3`):** [focused/main.tex](focused/main.tex) (`MD5 3d996974193621cf787a7ddbc0ece2e2`)
- **Expanded edition (`v2.01`, 26 pages, separate from focused Lean scope):** [P050_expanded_v2.01_f5d60b63.pdf](P050_expanded_v2.01_f5d60b63.pdf) (`MD5 f5d60b63efaa2109711885a19c675a80`)
  - **Hexagon Math (Expanded):** https://hexagonmath.org/2612.00464
  - **Zenodo (Expanded, all versions):** https://doi.org/10.5281/zenodo.24841887
  - **Public LaTeX source (Expanded, `v2.01`):** [expanded/main.tex](expanded/main.tex)

## Lean 4 Formalization & Palomar Registration

These results (focused edition) are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000010&version=1 (registration covers nine unconditional theorems only, tag `v2.03`; 4 claims take Lebedeva 2015, Thm. 1.5, the n-box theorem, or the BBNWZ `2 ≤ n ≤ 4` computer census, as applicable, as explicit hypotheses; the expanded edition remains separate).

- **Palomar Registry Entry (`PALOMAR-2026-12-07-000010` v1):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000010&version=1
  - Registers the nine headline unconditional theorems — cocompact reduction with Bieberbach–Zassenhaus discharged in Lean (`thm_2_1_cocompact`), universal mutual-preservation midpoint disjointness (`thm_2_3_midpoint_disjoint`), unconditional 0-dimensional bound `N(Γ) ≤ 2^n` (`cor_zero_dim_le_two_pow`), normal-abelian sector restricted-sum bound (`cor_2_4_normal_abelian`) and full abelian point-group bound `W(Γ) ≤ 2^n` (`cor_2_4_abelian`), unweighted `ℚ`-reducible fibration existence and counting bound (`thm_2_6_fibration`), minimal-dimension counterexample structure (`cor_1_3_minimal_counterexample`), computer-free 3D cubic counting bound `M(Γ) ≤ 7` (`thm_2_11_dim3_cubic`), and the complete computer-free proof of Lebedeva's conjecture `M(Γ) ≤ 2^n` for all discrete `Γ ≤ Isom(E^n)` with `n ≤ 3` (`thm_2_11_dim_le_3`) — proved in Lean 4.35.0 (`module` mode) from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `native_decide`, and zero `sorry`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `LebedevaOrbifolds`, Mathlib `v4.35.0`; tagged [`v2.00`](https://github.com/david44hello/paper_lebedeva-2015-conjecture-flat-orbifolds/tree/v2.00/lean)): all 33 mapped declarations (29 unconditional plus 4 declarations explicitly parameterized by named `Prop` hypotheses for Lebedeva 2015 Thm. 1.5 box rigidity or the dual-implementation 5,019-type BBNWZ computer census in dimensions `2 ≤ n ≤ 4`), Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts. Start with [lean/README.md](lean/README.md).
- **[comparator/](comparator/)** — standalone 33-target full-library `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)), configuration ([comparator/comparator.json](comparator/comparator.json)), and instructions. See [comparator/README.md](comparator/README.md).

## What is in this repository

- `P050_focused_v3.pdf` and `focused/` — frozen PDF and public LaTeX source for the focused edition (`v3`).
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

- **Paper PDFs and LaTeX source (`P050_focused_v3.pdf`, `P050_expanded_v2.01_f5d60b63.pdf`, `focused/`, `expanded/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (55 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:05:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
