# `AbSurfStrongTate` — Lean 4 Formalization

This folder contains the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization for *Stable potential automorphy for all abelian surfaces and the strong Tate conjecture for products*.

Nine core algebraic, group-theoretic, representation-theoretic, and Hodge-combinatorial engines are proved unconditionally from Lean's three standard axioms alone (`sec_1_3_monodromy_and_cyclic_det`, `lem_2_1_conjugation_persistence_and_local_lift`, `sec_2_2_goursat_psl2_joint_image`, `sec_3_3_and_4_2_4_4_representation_engines`, `sec_5_4_galois_brauer_pole_descent`, `sec_5_5_d4_cycle_lemma_and_sharp_obstruction`, `sec_6_2_alternating_section_exclusion`, `sec_6_3_sylow2_disjointness`, and `sec_6_4_unbounded_fitting_height_semidirect`). Four conditional paper-level assemblies (`thm_A_and_thm_B_stable_potential_automorphy_and_lifts`, `thm_C_strong_tate_products_and_sharp_d4`, `thm_D_universal_odd_degree_tower`, and `prop_6_4_mixed_signature_unbounded_fitting_height`) chain these unconditional engines with explicit typed interfaces for the cited automorphy-lifting, base-change, Rankin–Selberg, Brauer-induction, Mumford–Tate, and Galois-realization inputs (zero custom axioms; interface consistency is proved by two constructive witnesses `nv_stable_lifting_and_tower_interfaces` and `nv_strong_tate_and_cycle_interfaces`).

For a full theorem-by-theorem guide and exact disclosure of every typed interface, see [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

Install Lean 4 (`v4.35.0`) via `elan`, fetch Mathlib `v4.35.0` (matching `lake-manifest.json`), and run from this directory:

```bash
lake build AbSurfStrongTate && lake env lean PrintAxioms.lean
```

Every declaration in `PrintAxioms.lean` prints only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry` placeholders and zero custom axioms in the proof library.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
