# Cryptographic Timestamp Proof — paper_abelian-surfaces-strong-tate (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_abelian-surfaces-strong-tate (v2)`
- **Proof Package Generated:** `2026-12-23 02:21:06 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `50a31dc3af5aaac9e81b96af1a1da1aafb998cfab69bf87595668b6e96390212`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:21:00 UTC** (signed by DigiCert, serial `0x278D142BE5B198D80F2BABD2E2A5E279`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `abelian_surfaces_strong_tate_v2.pdf` | 548,884 | `83eb3a7e5cd994ddbcc3545790198707f69fc9c308ec322b07f1f8b70440af97` |
| `abelian_surfaces_strong_tate_v2_source.zip` | 46,418 | `359a9ab18277f55d386154f0e834c3600817881a829e1e3b5babd1401ec61148` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `50a31dc3af5aaac9e81b96af1a1da1aafb998cfab69bf87595668b6e96390212`) at **`2026-12-23 02:21:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `abelian_surfaces_strong_tate_v2.pdf.tsr` certifies `abelian_surfaces_strong_tate_v2.pdf` (SHA-256 `83eb3a7e5cd994ddbcc3545790198707f69fc9c308ec322b07f1f8b70440af97`) at **`2026-12-23 02:21:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `50a31dc3af5aaac9e81b96af1a1da1aafb998cfab69bf87595668b6e96390212`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `abelian_surfaces_strong_tate_v2.pdf.ots` certifies `abelian_surfaces_strong_tate_v2.pdf` (SHA-256 `83eb3a7e5cd994ddbcc3545790198707f69fc9c308ec322b07f1f8b70440af97`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548880
- **GitHub:** https://github.com/david44hello/paper_abelian-surfaces-strong-tate/releases/tag/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548880`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_abelian-surfaces-strong-tate/releases/tag/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_abelian-surfaces-strong-tate`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `abelian_surfaces_strong_tate_v2.pdf` and `abelian_surfaces_strong_tate_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
