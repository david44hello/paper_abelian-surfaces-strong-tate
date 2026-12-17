# Comparator Configuration for `AbSurfStrongTate`

This directory holds the statement-side `Challenge.lean` (`13` deliberate `sorry` placeholders matching the `13` substantive research-level targets in `AbSurfStrongTate.Paper.Statements`) and `comparator.json` for sandboxed verification with `lake comparator`.

## How to verify

With `lean/` and `comparator/` staged together in a `lake comparator` workspace (with `lakefile.toml` and `lake-manifest.json` matching `v4.35.0`), run standard mode, paranoid mode, and standalone `nanoda 0.4.32` mode via `external_kernels` pointing to the `nanoda 0.4.32` binary:

```bash
lake comparator comparator.json
lake comparator --paranoid comparator.json
```

All `13` targets in `comparator.json` are checked against `AbSurfStrongTate` with permitted axioms `["propext", "Classical.choice", "Quot.sound"]` alone.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
