# Cryptographic Timestamp Proof — paper_lebedeva-2015-conjecture-flat-orbifolds (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_lebedeva-2015-conjecture-flat-orbifolds (expanded-v3)`
- **Proof Package Generated:** `2026-12-23 15:08:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `50feb195cb3d2bd2b00a635f1c0745b354198da9d099f184b3f72fbdac637f6f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:08:20 UTC** (signed by DigiCert, serial `0xC7D1BD8CF7E65EA7558FDF660312CCEE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981319 at 2026-12-23 15:19:56 UTC** (block hash `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `P050_expanded_v3.pdf` | 853,399 | `c214ab274d9394d133eb793fb214a8880efa4ddd984096fd22309b560587d40f` |
| `P050_expanded_v3_source.zip` | 646,143 | `24d27216699191298e152d448d447b88a5a3bab8d16479c6ecd8c921ad2b00c8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `50feb195cb3d2bd2b00a635f1c0745b354198da9d099f184b3f72fbdac637f6f`) at **`2026-12-23 15:08:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `P050_expanded_v3.pdf.tsr` certifies `P050_expanded_v3.pdf` (SHA-256 `c214ab274d9394d133eb793fb214a8880efa4ddd984096fd22309b560587d40f`) at **`2026-12-23 15:08:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `50feb195cb3d2bd2b00a635f1c0745b354198da9d099f184b3f72fbdac637f6f`) — **Confirmed in Bitcoin block #981319 at `2026-12-23 15:19:56 UTC`** (block `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`).
- **OpenTimestamps (`.ots`):** `P050_expanded_v3.pdf.ots` certifies `P050_expanded_v3.pdf` (SHA-256 `c214ab274d9394d133eb793fb214a8880efa4ddd984096fd22309b560587d40f`) — **Confirmed in Bitcoin block #981319 at `2026-12-23 15:19:56 UTC`** (block `00000000000000000001b5de86ee668b9dc823a7b276027e63519d1802d0a839`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `P050_expanded_v3.pdf` and `P050_expanded_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
