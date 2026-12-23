# Cryptographic Timestamp Proof — paper_lebedeva-2015-conjecture-flat-orbifolds (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_lebedeva-2015-conjecture-flat-orbifolds (v4)`
- **Proof Package Generated:** `2026-12-23 15:29:03 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `581155ae130492bcf240c76dbce5dec306e855bf2811e97a88f633cfe5494eee`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:29:01 UTC** (signed by DigiCert, serial `0x297133A47B2D356158AC57412203AB4A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:29 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `P050_focused_v4.pdf` | 815,287 | `5b3c20c504efb5a1a497d092f940bf7c4db7075448f6b640592c66083e827317` |
| `P050_focused_v4_source.zip` | 640,012 | `a119968d207482268e7d7f5a4b0f9c05a7909a96134788be16ddbbc7840cce57` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `581155ae130492bcf240c76dbce5dec306e855bf2811e97a88f633cfe5494eee`) at **`2026-12-23 15:29:01 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `P050_focused_v4.pdf.tsr` certifies `P050_focused_v4.pdf` (SHA-256 `5b3c20c504efb5a1a497d092f940bf7c4db7075448f6b640592c66083e827317`) at **`2026-12-23 15:29:01 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `581155ae130492bcf240c76dbce5dec306e855bf2811e97a88f633cfe5494eee`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:29 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `P050_focused_v4.pdf.ots` certifies `P050_focused_v4.pdf` (SHA-256 `5b3c20c504efb5a1a497d092f940bf7c4db7075448f6b640592c66083e827317`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:29 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `P050_focused_v4.pdf` and `P050_focused_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
