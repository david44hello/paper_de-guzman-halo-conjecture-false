# Cryptographic Timestamp Proof — paper_de-guzman-halo-conjecture-false (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_de-guzman-halo-conjecture-false (v4)`
- **Proof Package Generated:** `2026-12-26 00:55:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `288e11e67bcf74577289311b1ea1ed63aa6588ca19ca57dc2400db0f96ad8d97`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 00:55:25 UTC** (signed by DigiCert, serial `0x6CA689A5A0F35E24997F842625DC3017`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 00:55 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `halo_disproof_v4.pdf` | 946,478 | `5b25d746fc7665a6833b33b0f20e40380f11a32d177af6f4fe164f4a7738df39` |
| `halo_disproof_v4.tex` | 161,034 | `3241a5f4fc3e149da9c845cb4248f9f8808513556138f2b74dd81a0ec72debc8` |
| `halo_disproof_v4_source.zip` | 51,334 | `26c23c877e1037cf381042f392d8c625b334a84076f9845713fbde99f42cd9f4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `288e11e67bcf74577289311b1ea1ed63aa6588ca19ca57dc2400db0f96ad8d97`) at **`2026-12-26 00:55:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `halo_disproof_v4.pdf.tsr` certifies `halo_disproof_v4.pdf` (SHA-256 `5b25d746fc7665a6833b33b0f20e40380f11a32d177af6f4fe164f4a7738df39`) at **`2026-12-26 00:55:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `288e11e67bcf74577289311b1ea1ed63aa6588ca19ca57dc2400db0f96ad8d97`) — **Pending Bitcoin confirmation — submitted 2026-12-26 00:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `halo_disproof_v4.pdf.ots` certifies `halo_disproof_v4.pdf` (SHA-256 `5b25d746fc7665a6833b33b0f20e40380f11a32d177af6f4fe164f4a7738df39`) — **Pending Bitcoin confirmation — submitted 2026-12-26 00:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25639955
- **GitHub:** https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25639955`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/tree/v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_de-guzman-halo-conjecture-false`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_de-guzman-halo-conjecture-false (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `halo_disproof_v4.pdf` and `halo_disproof_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
