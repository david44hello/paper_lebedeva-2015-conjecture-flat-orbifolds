# Counting Singularities of Flat Orbifolds: Lebedeva's Conjecture Resolved up to Dimension 4 and for Abelian Point Groups

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Paper (Focused `v4`, December 23, 2026; Expanded `v3`, December 23, 2026)

- **Focused edition (`v4`, 22 pages):** [P050_focused_v4.pdf](P050_focused_v4.pdf) (`MD5 f892067fe6ee74f05676e889ddf656a8`)
  - **Permanent record (Focused):** https://mathpreprints.org/MXOUF.XRGZQ
  - **Hexagon Math (Focused):** https://hexagonmath.org/2612.00465
  - **Zenodo (`v4`):** https://doi.org/10.5281/zenodo.25571923 · **Zenodo (Focused, all versions):** https://doi.org/10.5281/zenodo.24841896
  - **Public LaTeX source (Focused, `v4`):** [focused/P050_focused_v4.tex](focused/P050_focused_v4.tex) (and [focused/main.tex](focused/main.tex))
- **Expanded edition (`v3`, 26 pages):** [P050_expanded_v3.pdf](P050_expanded_v3.pdf) (`MD5 115e8875dff848b61858dae3df687c72`)
  - **Permanent record (Expanded):** https://mathpreprints.org/PPXRH.QFCPT
  - **Hexagon Math (Expanded):** https://hexagonmath.org/2612.00464
  - **Zenodo (Expanded, `v3`):** https://doi.org/10.5281/zenodo.25570617 · **Zenodo (Expanded, all versions):** https://doi.org/10.5281/zenodo.24841887
  - **Public LaTeX source (Expanded, `v3`):** [expanded/P050_expanded_v3.tex](expanded/P050_expanded_v3.tex) (and [expanded/main.tex](expanded/main.tex))

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_lebedeva-2015-conjecture-flat-orbifolds/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-07-000010` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000010&version=1 registers 9 selected statements, namely Theorems 2.1, 2.3, 2.6, and 2.11, Corollaries 1.3 and 2.4, and the unconditional zero-dimensional bound, on tag https://github.com/david44hello/paper_lebedeva-2015-conjecture-flat-orbifolds/tree/v2.03/lean ). 29 of 33 checked statements are proved unconditionally (Section 1.1 basic counting identity and integer-lattice example, Theorem 2.1 on cocompact reduction with Bieberbach–Zassenhaus proved in Lean, Section 2.2 lift disjointness and zero-dimensional bound, Lemma 2.2, Theorem 2.3, Corollary 2.4, Proposition 2.5, Theorem 2.6, Example 2.7, Lemmas 2.8 and 2.9, Corollary 1.3 on minimal counterexamples, Theorem 2.11 for three-dimensional cubic groups and all discrete groups up to dimension 3, the dimension-1 row of Table 2, Theorem 2.12, Proposition 3.1, Theorems 3.2 and 3.3, Proposition 3.4, and the three lower-bound families of Conjecture 5.3 without the primitivity adjectives, subject to explicit finiteness inputs on maximal finite subgroup classes where stated and the stated lower-dimensional induction hypotheses in Theorem 2.1, Proposition 3.1, and part 3 of Theorem 3.2), and 4 (Section 1.1 equality rigidity, the dimension up to 5 cocompactness clause of Theorem 1.1, the strict inequality clause of Theorem 2.10 for dimensions at least 2, and the dimension up to 4 and weighted clauses of Theorem 1.4) are proved from two explicit hypotheses comprising Lebedeva's box-rigidity theorem (for equality rigidity and the strict clause of Theorem 2.10) and our own dual-implementation computer census of all 5,019 BBNWZ crystallographic types in dimensions 2 through 4 (for the dimension up to 5 clause of Theorem 1.1 and the dimension up to 4 and weighted clauses of Theorem 1.4), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Lebedeva's box-rigidity theorem, our own 5,019-type computer census, the exact counts and histograms of Theorem 1.4 and Table 2 for dimensions 2, 3, and 4 covering 17, 219, and 4,783 types with equality for 2, 5, and 15 of them, the primitivity adjectives in the Conjecture 5.3 lower bounds, open Conjectures 5.1–5.3, and all additional expanded-edition results are not formalized as stated.

## What is in this repository

- `P050_focused_v4.pdf` and `focused/` — frozen PDF and public LaTeX source for the focused edition (`v4`).
- `P050_expanded_v3.pdf` and `expanded/` — frozen PDF and public LaTeX source for the expanded edition (`v3`).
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

- **Paper PDFs and LaTeX source (`P050_focused_v4.pdf`, `P050_expanded_v3.pdf`, `focused/`, `expanded/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (55 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:05:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:29:01 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981322** (`2026-12-23 15:39:55 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](timestamps/expanded-v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:08:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
