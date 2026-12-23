# Cryptographic Timestamp Proof — paper_de-guzman-halo-conjecture-false (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_de-guzman-halo-conjecture-false (v3)`
- **Proof Package Generated:** `2026-12-23 14:10:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `86ce8b7a67684d99095be567645519890f110e58193fdc4d08a5ab878c148bc8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:10:27 UTC** (signed by DigiCert, serial `0xDE355FA777AE99B820D6F4B625121C7A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `halo_disproof_v3.pdf` | 948,365 | `39a11b79829bd702e4250785a2b5676cf8ab347cec2a11c0cb95fc73206f1258` |
| `halo_disproof_v3.tex` | 161,418 | `10331d4d10f63678b545c18d50ffcfdc8e464e5e57890fd630fab51a90dc918c` |
| `halo_disproof_v3_source.zip` | 51,555 | `9057c900441ca246962d2e6d9a117e5d58cbf353d9c201c68de317d9eb0f4812` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `86ce8b7a67684d99095be567645519890f110e58193fdc4d08a5ab878c148bc8`) at **`2026-12-23 14:10:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `halo_disproof_v3.pdf.tsr` certifies `halo_disproof_v3.pdf` (SHA-256 `39a11b79829bd702e4250785a2b5676cf8ab347cec2a11c0cb95fc73206f1258`) at **`2026-12-23 14:10:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `86ce8b7a67684d99095be567645519890f110e58193fdc4d08a5ab878c148bc8`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `halo_disproof_v3.pdf.ots` certifies `halo_disproof_v3.pdf` (SHA-256 `39a11b79829bd702e4250785a2b5676cf8ab347cec2a11c0cb95fc73206f1258`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567862
- **GitHub:** https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567862`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_de-guzman-halo-conjecture-false`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_de-guzman-halo-conjecture-false (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `halo_disproof_v3.pdf` and `halo_disproof_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
