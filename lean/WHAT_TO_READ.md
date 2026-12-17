# What to Read — `AbSurfStrongTate`

This guide maps the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization to *Stable potential automorphy for all abelian surfaces and the strong Tate conjecture for products*, states clearly what is proved unconditionally versus conditionally given explicit typed interfaces, and records proof-route notes.

## 1. Unconditional Pure-Mathlib Core Engines (`9` Targets, Three Standard Axioms Alone)

All nine declarations below live in `AbSurfStrongTate/Paper/Statements.lean`, are compared by `lake comparator`, contain zero `sorry`, and depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external interfaces:

1. **`sec_1_3_monodromy_and_cyclic_det`** (`Proofs/MonodromyAndDet.lean`, Sections 1.3 & 5.3):
   - Uniqueness of tempered monodromy string multiplicities `m : ℕ →₀ ℕ` from the semisimplified Weil support multiset `weilSupport m` via top-down peeling of the maximum exponent.
   - Exact cyclic block-shift Frobenius determinant identity `det (I - X Φ(f, A)) = det (I - X^{f+1} A)` over any commutative ring `R`, proved by induction via block Schur complements.
2. **`lem_2_1_conjugation_persistence_and_local_lift`** (`Proofs/ConjugationPersistence.lean`, Section 2.1, Lemma 2.1, Section 3.2):
   - General conjugation-commutator persistence (`conjProducts c ≤ W` whenever every `G`-conjugate of `c` lies in `W`), perfect-subgroup persistence under abelian extensions, general exchanged-factor persistence (`P ⊔ Q ≤ conjProducts c`), and general root-group persistence.
   - Concrete perfection and persistence of `SL₂(K)` inside the exact generated subgroup `sl2WithConj K = SL₂(K) ⋊ ⟨diag(1, -1)⟩`, two preserved `SL₂(K)` planes inside `sl2WithConj K × sl2WithConj K`, exchanged `SL₂(K)²` inside `ExchangedPair (SL₂(K))`, and `Sp₄(K)` inside `sp4WithConj K = Sp₄(K) ⋊ ⟨diag(I₂, -I₂)⟩` (with explicit symplectic block elimination proving generation of `Sp₄(K)` by upper and lower symmetric unipotents).
   - Section 2.1 canonical-lift arithmetic: Hasse bound `0 < p < 2 √q`, mod-`p` splitting `X² - p X + q = (X - 1)(X + 1)` with `1 ≠ -1`, and distinct opposite mod-`q` unit roots `p ≠ -p`.
3. **`sec_2_2_goursat_psl2_joint_image`** (`Proofs/GoursatPSL2.lean`, Sections 2.2 & 3.2):
   - Goursat's lemma for arbitrary subdirect products `H ≤ G₁ × G₂`.
   - Trivial projective centralizer of `SL₂(K)` in `GL₂(K)`.
   - Full `SL₂(𝔽_q)²` joint image (`q ≥ 5` prime) whenever a subdirect product is not the graph of an automorphism of `PSL₂(𝔽_q)`.
4. **`sec_3_3_and_4_2_4_4_representation_engines`** (`Proofs/RepEngines.lean`, Sections 3.3, 4.2, 4.3, 4.4):
   - Section 3.3 independent-`SL₂²` eigenvalue avoidance over any infinite field `K`, forcing trivial central character `χ = 1`.
   - Section 4.2 quaternionic Rosati orthogonal normalization, real determinant-`-1` square positivity (`b(t)² = 1`), and unconditional trace recovery formula `(4.4)`.
   - Section 4.3 absence of elements of projective order `5` in `PGL₂(ℚ(√(-d)))` (`d > 0`, via 2×2 Cayley–Hamilton) and of order `5` in `GL₃(ℚ)` (via irreducibility of `Φ₅`).
   - Section 4.4 exterior-square identities `∧²(s ⊗ M)` and `∧²(∧²_prim V) = Sym² V` (`Sp₄ → SO₅`), together with rank-2/3 splitting exclusion.
5. **`sec_5_4_galois_brauer_pole_descent`** (`Proofs/BrauerPoleDescent.lean`, Section 5.4):
   - Solvable quotient preservation under restriction to `U_J`.
   - Exact Frobenius reciprocity `groupInner χ (indClassFn J lam) = groupInner (χ|_J) lam` for finite-group class functions.
   - Signed integral Brauer pole-order sum identity `(5.7)`.
6. **`sec_5_5_d4_cycle_lemma_and_sharp_obstruction`** (`Proofs/D4CycleObstruction.lean`, Section 5.5):
   - Scalar commutant and full 4-dimensional `M₂(ℚ)` span of the signed-permutation dihedral group `D₄`.
   - Full 4-dimensional joint Hodge cocharacter space for both `b_N ≤ 2` configurations: same-field inequivalent types `(v₁, v₂)` and opposite reflection classes `(v₁, v₃)`.
   - Exact dimension `4 < 6` of the joint Hodge cocharacter space for the `b_N = 3` triple `(v₁, v₂, v₃)`.
   - Exact equivalence of the full `D₄`-orbit Hodge invariance test on all `4096` exterior monomials with the closed-form weight relation `w₁ = w₂ = -w₃ / 2`.
   - Exact closed-form generating polynomials `Lefschetz = (1 + X²)⁶` and `Hodge = (1 + X²)⁶ + 4 X⁴ (1 + X²)²`, giving `19 / 28 / 19` Hodge classes versus `15 / 20 / 15` divisor classes in degrees `4, 6, 8`.
7. **`sec_6_2_alternating_section_exclusion`** (`Proofs/AlternatingExclusion.lean`, Section 6.2):
   - Closure of `¬ HasSection · S` (for simple non-abelian `S`) under subgroups, quotients, extensions, finite products, and solvable groups.
   - Disjoint `r`-cycles inside `A_n` producing elementary abelian rank `d + 1` for odd prime `r` and `r (d + 1) ≤ n`.
   - Elementary abelian `r`-rank bound `≤ d` for finite `r`-subgroups of `GL_d(F)` (`r > d`, `(r : F) ≠ 0`), proved via the second-center determinant argument over `AlgebraicClosure F`.
   - Exact `p`-group cardinality `p^{k d²}` of the congruence kernel `ker(GL_d(ℤ / p^{k+1} ℤ) → GL_d(ℤ / p ℤ))`.
   - Uniform threshold `n₀ ≥ 5` excluding `A_n` (`n ≥ n₀`) as a section of `GL_d(ℤ / p^{k+1} ℤ)` and of every group of order `≤ m`.
8. **`sec_6_3_sylow2_disjointness`** (`Proofs/SylowDisjointness.lean`, Section 6.3):
   - Odd index `> 1`, trivial normal core, and surjective sign for every Sylow `2`-subgroup `H ≤ S_n` (`n ≥ 5`).
   - Product disjointness `(6.2)`: every quotient of `∏ S_{n_i}` free of `A_{n_i}` sections kills every `A_{n_i}` factor and is surjected onto by `∏ H_i`.
9. **`sec_6_4_unbounded_fitting_height_semidirect`** (`Proofs/FittingHeight.lean`, Section 6.4):
   - Faithful `Δ`-action, commutator saturation `V ≤ [G, G]`, trivial normal core and full normal closure of `H' = Δ`, non-subnormality of `H'`, exact Fitting subgroup `Fit(G) = V`, exact Fitting-height jump `HasFittingHeightLE G (k + 1) ↔ HasFittingHeightLE Δ k`, and solvability preservation for `G = V ⋊ Δ`.
   - Unbounded solvable Fitting height by iteration with fresh odd primes.
   - Central-involution index bound `≤ 2` for every subgroup of `C₂ × R`.

## 2. Constructive Interface Consistency Witnesses (`2` Library Theorems)

Proved unconditionally in `AbSurfStrongTate/Proofs/NonVacuityAndAssemblies.lean` (re-exported by `AbSurfStrongTate` and verified in `PrintAxioms.lean`):

- **`nv_stable_lifting_and_tower_interfaces`**: constructive nontrivial model inhabiting `StableAutomorphyInterface`, `UniversalTowerInterface`, and `MixedSolvableInterface` (using `p = 11`, `q = 131`, `dimBound = 4`, `stageDegree j = 5 + j`).
- **`nv_strong_tate_and_cycle_interfaces`**: constructive nontrivial model inhabiting `StrongTateInterface` with both a `b_N ≤ 2` product of positive cycle rank and a `b_N = 3` product witnessing the sharp boundary.

## 3. Conditional Paper-Level Main-Theorem Assemblies (`4` Targets, Zero Custom Axioms)

The geometric, automorphic-lifting, base-change, analytic Rankin–Selberg, integral Brauer-induction, Mumford–Tate, and Galois-realization theorems cited by the paper lie outside current Mathlib (`v4.35.0`). They are represented transparently as explicit typed record parameters in `Defs/Core.lean` (zero custom `axiom` declarations), and the four assemblies genuinely discharge our unconditional core engines into those interfaces:

- **`thm_A_and_thm_B_stable_potential_automorphy_and_lifts`** (`PROVED GIVEN StableAutomorphyInterface`): discharges proved `sp4InWithConj` persistence, `ExchangedPair` persistence, Goursat `SL₂²` joint image, and Section 2.1 local arithmetic into the cited `[BCGP]` / `[BLGGT]` / `[Gee]` / `[FLHS]` / `[AKT]` / `[AC]` / `[HeC]` / `[Ki]` / `[Hen]` / `[Ram]` / `[GJ]` / `[La]` / `[Tu]` / `[JL]` interface.
- **`thm_C_strong_tate_products_and_sharp_d4`** (`PROVED GIVEN StrongTateInterface`): applies Section 5.4 Frobenius reciprocity to the `[SeR]` Brauer decomposition to derive `poleOrderAtOne X r = ⟨cohomChar, twistChar⟩` unconditionally across all `b_N`, discharges both pairwise `D₄` full-torus spans from Section 5.5 into the cited `[MZ]` / `[Lom]` / `[Com]` interface for `b_N ≤ 2`, and pairs this with the unconditional `b_N = 3` polynomial obstruction `(1 + X²)⁶ + 4 X⁴ (1 + X²)²`.
- **`thm_D_universal_odd_degree_tower`** (`PROVED GIVEN StableAutomorphyInterface, UniversalTowerInterface`): genuinely chains Section 6.2 alternating-section exclusion (for any extension of a group of order `≤ baseDegree` by any subquotient `HasSection (∏ GL_d(ℤ / p^{k+1} ℤ)) N`) into Section 6.3 Sylow-2 disjointness to derive `A_{n_i}`-vanishing and `∏ H_i` surjectivity unconditionally.
- **`prop_6_4_mixed_signature_unbounded_fitting_height`** (`PROVED GIVEN StableAutomorphyInterface, MixedSolvableInterface`): chains Section 6.4 augmentation semidirect products, non-subnormality, unbounded Fitting height, and the central-involution index-`≤ 2` bound into the cited `[FeL]` realization interface.

## 4. Route Differences

- In `sec_6_2_alternating_section_exclusion`, the `r`-rank bound for finite `r`-subgroups `P ≤ GL_d(F)` (`r > d`, `(r : F) ≠ 0`) is proved directly over `AlgebraicClosure F` via strong induction on `d`: if `Z(P)` contains a non-scalar element `g`, explicit polynomial division of `X^{r^m} - 1` yields a `P`-invariant splitting `V = ker(T - ζ I) ⊕ range(T - ζ I)`; if `Z(P)` is scalar and `P` is non-abelian, an element `x ∈ Z₂(P) \ Z(P)` produces a nontrivial scalar commutator `ζ • I` with `ζ^d = det[x, y] = 1` and `ζ^{r^k} = 1`, contradicting `gcd(d, r^k) = 1`.
- In `sec_5_5_d4_cycle_lemma_and_sharp_obstruction`, the 4096-monomial degree counts are factored algebraically across the three 16-element surface factors conditioned on the five admissible weight vectors `{(0, 0), (±1, 0), (0, ±1)}`, avoiding brute-force enumeration over `4096` tuples while remaining 100% kernel-checked.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
