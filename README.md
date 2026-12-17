# Strong Tate Conjecture Proved for Products of Two Abelian Surfaces over Totally Real Fields

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25318208](https://doi.org/10.5281/zenodo.25318208)

This repository contains the frozen manuscript (`v201`), public LaTeX source, pure-Mathlib Lean 4 formalization companion (`lean/` and `comparator/`), and `TauCeti` deepening companion (`lean_tauceti/`) for *Strong Tate Conjecture Proved for Products of Two Abelian Surfaces over Totally Real Fields*.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/abelian_surfaces_strong_tate_v201.pdf` | Frozen `v201` manuscript PDF (30 pages) |
| `paper/abelian_surfaces_strong_tate.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`AbSurfStrongTate`, `15` mapped declarations: `9` unconditional core engines + `2` consistency witnesses + `4` conditional assemblies of Theorems A–D and Proposition 6.4, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `lean_tauceti/` | `TauCeti` (`rev 040e460d`) deepening companion (`AbSurfStrongTateTauCeti`, `27` unconditional declarations across `7` modules, `0` custom axioms) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **`lean/` & `comparator/`:** Nine unconditional pure-Mathlib core engines (algebraic, group-theoretic, representation-theoretic, and Hodge-combinatorial steps), two constructive consistency witnesses, and four conditional paper-level assemblies of Theorems A–D and Proposition 6.4 (`0` custom axioms; checked with `lake comparator` using `nanoda 0.4.32`).
- **`lean_tauceti/`:** Twenty-seven unconditional proofs over `TauCeti` (`rev 040e460d`) discharging integral Brauer induction into linear characters of solvable subgroups, number-field Lemma 2.1 complex conjugation on arbitrary non-normal totally real fields, Galois tower descent `(5.6)` and `(6.2)`, Chebotarev density and successive prime selection, elliptic-curve Hasse/ordinary-reduction/11–43/quadratic-twist models, `q`-adic Hensel unit roots, and §5.5 CM-module pairwise surjectivity (`0` custom axioms).

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`comparator/README.md`](comparator/README.md), and [`lean_tauceti/README.md`](lean_tauceti/README.md) for verification instructions and theorem-by-theorem scope disclosures.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build AbSurfStrongTate && lake env lean PrintAxioms.lean)
(cd lean_tauceti && lake build AbSurfStrongTateTauCeti && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check (`nanoda 0.4.32`), see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, `TauCeti` deepening companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, `lean_tauceti/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
