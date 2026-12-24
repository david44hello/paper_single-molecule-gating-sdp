# Cryptographic Timestamp Proof — paper_single-molecule-gating-sdp (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_single-molecule-gating-sdp (v2)`
- **Proof Package Generated:** `2026-12-24 06:18:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5553a93f0c636765c4cbc9526a7b9a93c263ae91c77def4414f14ee7012e2474`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 06:18:22 UTC** (signed by DigiCert, serial `0x88BC62956C976482C03E929DB2F87FC6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 06:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `single_molecule_gating_sdp_v2.pdf` | 1,073,005 | `173e4941a49a5c3e3b52cffa73e146741c5d9738161435f388e1e7a76baccda5` |
| `single_molecule_gating_sdp_v2.tex` | 125,854 | `5615a1eef8f1cd081c1b8adf27bdbc64ca86ab5110dfd9e1d75227b1f0e297c5` |
| `single_molecule_gating_sdp_v2_source.zip` | 187,122 | `84f3b9b62466d8ea932ffa1b3d846c3e3e567752da44ecd0fc58abc949058fd4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5553a93f0c636765c4cbc9526a7b9a93c263ae91c77def4414f14ee7012e2474`) at **`2026-12-24 06:18:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `single_molecule_gating_sdp_v2.pdf.tsr` certifies `single_molecule_gating_sdp_v2.pdf` (SHA-256 `173e4941a49a5c3e3b52cffa73e146741c5d9738161435f388e1e7a76baccda5`) at **`2026-12-24 06:18:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5553a93f0c636765c4cbc9526a7b9a93c263ae91c77def4414f14ee7012e2474`) — **Pending Bitcoin confirmation — submitted 2026-12-24 06:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `single_molecule_gating_sdp_v2.pdf.ots` certifies `single_molecule_gating_sdp_v2.pdf` (SHA-256 `173e4941a49a5c3e3b52cffa73e146741c5d9738161435f388e1e7a76baccda5`) — **Pending Bitcoin confirmation — submitted 2026-12-24 06:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25454817
- **GitHub:** https://github.com/david44hello/paper_single-molecule-gating-sdp/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25454817`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_single-molecule-gating-sdp/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_single-molecule-gating-sdp`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `single_molecule_gating_sdp_v2.pdf` and `single_molecule_gating_sdp_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
