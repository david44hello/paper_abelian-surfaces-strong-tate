# Strong Tate Conjecture Proved for Products of Two Abelian Surfaces over Totally Real Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v2
**Permanent record:** https://mathpreprints.org/YECMB.TZUDN
**Zenodo DOI (v2):** https://doi.org/10.5281/zenodo.25548880
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25318208
**Hexagon preprint:** https://hexagonmath.org/2612.03309
**Timestamp proofs:** https://github.com/david44hello/paper_abelian-surfaces-strong-tate/tree/main/timestamps

[Read the v2 paper](paper/abelian_surfaces_strong_tate_v2.pdf) · [v2 LaTeX source](paper/abelian_surfaces_strong_tate_v2.tex)

## Abstract

For any finite collection of abelian surfaces over totally real fields F we construct one totally real number field B of odd degree over the rationals and an arbitrarily long list of rational primes split completely in all FB. Over every totally real U containing FB in which any two listed primes still split completely, and over every further tower of cyclic extensions of arbitrary signature, all cohomology groups of every abelian surface geometrically isogenous to a listed one have genuine isobaric automorphic realizations with their full local parameters. This includes forms first defined over the new field. It gives stable modularity for elliptic curves over arbitrary quadratic extensions of totally real fields, including mixed signature. For surfaces with geometric endomorphism ring Z the realization over U comes from a parallel weight-two Siegel cusp. At the earlier surviving prime we also prove modularity for every pure, finitely ramified, distinguished ordinary symplectic lift over U of the restricted residual first cohomology with inverse cyclotomic multiplier. The weights 0,0,1,1 are nonregular. An inert auxiliary quadratic and a prescribed ordinary reduction keep the auxiliary induction irreducible through arbitrary permitted enlargements. A single infinite totally real tower of odd degrees and finite local degrees gives eventual automorphy even for surfaces first defined up the tower and can preserve the joint adelic division images in any fixed bounded dimension over a prescribed number field. Without any split-prime or potential extension hypothesis we prove the strong Tate conjecture in every codimension for products of two arbitrary abelian surfaces over a totally real field and after every tower of cyclic extensions. Either surface may occur to any positive power if its geometric rational endomorphism algebra is an indefinite quaternion algebra, split or division. One may append arbitrary CM elliptic curves and geometrically simple CM abelian surfaces. For the cycle equality we allow at most two distinct geometric isogeny classes of simple CM surfaces in the whole product per dihedral normal closure of order eight of their quartic endomorphism fields. This is automatic for the original pair. The completed functional equations and exact boundary pole orders in terms of Galois invariants hold without this restriction in every degree. On the stable fields the completed products are holomorphic away from the predicted poles, and individual surface cohomology groups admit Rankin–Selberg tests against arbitrary native cuspidal representations of every rank.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_abelian-surfaces-strong-tate/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 9 of 13 checked statements are proved unconditionally (the core algebraic, group-theoretic, and representation-theoretic engines of Section 1.3, Lemma 2.1, Section 2.2, Sections 3.3 and 4.2–4.4, Sections 5.4–5.5, and Sections 6.2–6.4), and 4 (conditional assemblies of Theorems A–D and Proposition 6.4) are proved conditionally from explicit interfaces for cited automorphy-lifting, base-change, Tate-conjecture, and analytic inputs as well as construction-specific premises of this paper (including cofinal stage coverage, stable-field transfer, and eventual splitting / finite local degrees from Section 6.3) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A–D and Proposition 6.4 themselves are not formalized in Lean as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:21:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
