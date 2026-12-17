# `AbSurfStrongTateTauCeti` — Local `TauCeti` Deepening Companion

This folder is the additive local `TauCeti` (`v4.35.0+patch1`) deepening companion to `AbSurfStrongTate` for *Stable potential automorphy for all abelian surfaces and the strong Tate conjecture for products*.

All `27` declarations across `7` modules (`BrauerInductionDescent`, `GaloisFieldTowers`, `ChebotarevAndSplitting`, `EllipticLocalModels`, `OppositeTraces`, `UnitRoots`, `CMModules`) are proved unconditionally from Lean's three standard axioms alone (`[propext, Classical.choice, Quot.sound]`), with zero `sorry` placeholders and zero conditional interfaces.

For the full theorem-by-theorem map and explicit scope boundary, see [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

With Lean 4 (`v4.35.0`) and the local `TauCeti` (`040e460d`) package staged at the path in `lakefile.toml`, run from this directory:

```bash
lake build AbSurfStrongTateTauCeti && lake env lean PrintAxioms.lean
```

Every declaration in `PrintAxioms.lean` prints only `[propext, Classical.choice, Quot.sound]`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
