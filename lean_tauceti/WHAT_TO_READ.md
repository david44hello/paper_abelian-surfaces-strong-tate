# What to Read — `AbSurfStrongTateTauCeti`

This additive local `TauCeti` companion removes non-Mathlib algebraic-number-theory, representation-theory, and elliptic-curve assumptions from the pure-Mathlib baseline `AbSurfStrongTate` using `TauCeti` (`v4.35.0+patch1`, rev `040e460d`). All `27` theorems below are proved unconditionally from Lean's three standard axioms alone with zero conditional interfaces.

## Modules (`7` Files, `27` Unconditional Theorems)

1. **`BrauerInductionDescent.lean` (`4` theorems, Section 5.4):**
   - `elementary_isSolvable`: every elementary subgroup of a finite group is nilpotent and solvable.
   - `character_mem_int_span_linear_nilpotent`: discharges `[SeR, §10.5, Thms 19–20]` — every finite-group complex character lies in the integer span of characters induced from linear characters of nilpotent (solvable) subgroups.
   - `brauer_signed_pairing_eq`: exact signed Frobenius-reciprocity identity `(5.7)` via `TauCeti.frobenius_reciprocity_classFunction`.
   - `exists_solvable_brauer_pole_descent`: combines integral Brauer induction with Frobenius reciprocity for any finite-dimensional complex representation and any class function.
2. **`GaloisFieldTowers.lean` (`4` theorems, Lemma 2.1, Section 5.4 eq. `(5.6)`, Section 6.3 eq. `(6.2)`):**
   - `conj_complexConjugationAt_fixes_totallyReal` and `conjProducts_le_fixingSubgroup_totallyReal`: actual number-field Lemma 2.1 — every conjugate of a ramified complex conjugation fixes every totally real intermediate field `W` pointwise (with zero normality hypothesis on `W`), placing the entire conjugation-product normal subgroup in `Gal(L / W)`.
   - `galois_compositum_quotient_of_subgroup`: actual Galois field-theory eq. `(5.6)` — `Gal(K ⊔ U_J / U_J)` is a quotient of `J`.
   - `fixedField_inf_eq_bot_of_restrictNormal_surj`: actual Galois field-theory eq. `(6.2)` — `fixedField H ⊓ D = ⊥` whenever `H` surjects onto `Gal(D / F)`.
3. **`ChebotarevAndSplitting.lean` (`7` theorems, Sections 2.1, 2.3, 6.3, 6.4):**
   - `filteredChebotarev`, `freshFrobenius`, `splitAllReal`, `conjugationCongruence`, `successivePrimes`, `classMarkers`, `splittingForcesDisjoint`: positive-density and density-one-filtered Chebotarev prime selection over number fields, simultaneous complete splitting in totally real fields, complex-conjugation congruence `q ≡ -1 [MOD p]` with `q > p²` across history-dependent Galois closures, and Chebotarev disjointness markers.
4. **`EllipticLocalModels.lean` (`7` theorems, Sections 2.1 & 2.3):**
   - `legendreEquation`, `legendreInvariants`, `rationalModel`, `multiplicativeEleven`, `reduction43`, `traceModel`, `traceEleven`: explicit Legendre curve `y² = x(x - 1)(x - λ)` (`λ = -44`, `v₁₁(λ) = 1`, `v₁₁(Δ) = 2`, unit `c₄`, minimal multiplicative reduction at `11`, smooth trace-zero reduction at `43` with no `𝔽₇` root), plus Hasse bound, ordinarity, Frobenius polynomial equation for any curve of trace `p`, and concrete witness `y² = x³ + x + 39` over `𝔽₁₃₁` with trace `11`.
5. **`OppositeTraces.lean` (`2` theorems, Section 2.1 eqs. `(2.2)–(2.3)`):**
   - `nonsquareTwistTrace` and `ordinaryTwistPair`: proves over every finite field of odd characteristic that the quadratic twist (`TauCeti` `quadraticTwistOf`) negates the Frobenius trace and preserves ordinarity.
6. **`UnitRoots.lean` (`2` theorems, Section 2.1 eq. `(2.3)`):**
   - `splitTrace` and `oppositeUnitRoots`: constructs actual `q`-adic integer roots `α, β ∈ ℤ_q` of `X² - p X + q` via Hensel's lemma, the opposite unit root `-α` for the quadratic twist, uniqueness, and distinct mod-`q` reductions `±p`.
7. **`CMModules.lean` (`1` theorem, Section 5.5 Cycle Lemma):**
   - `pairwiseFull`: proves the Section 5.5 joint cocharacter-module surjectivity theorem for any finite family of simple modules with isotypic multiplicity at most two and full pairwise projections.

## Explicit Scope Boundary

Nonregular Siegel/Hilbert automorphy lifting (`[BCGP]`, `[BLGGT]`, `[Gee]`, `[FLHS]`, `[AKT]`), cyclic base change and automorphic induction (`[AC]`, `[HeC]`, `[HT]`), symmetric-power / exterior-square / Rankin–Selberg analytic theory (`[NT]`, `[Ki]`, `[Hen]`, `[Ram]`, `[GJ]`, `[JPS]`, `[JS]`, `[Co]`, `[GS]`), converse Hasse/Waterhouse existence (`[Wat, Thm 4.1]`), Serre–Tate canonical lifts, Siegel moduli schemes (`[Ch]`), Moret-Bailly specialization (`[MB]`), Mumford–Tate / Hodge cycle theory (`[MZ]`, `[Lom]`, `[Com]`), and Fehm–Legrand realization (`[FeL]`) remain outside current Lean libraries and are carried explicitly as typed interfaces in the Step-1 pure-Mathlib baseline `AbSurfStrongTate`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
