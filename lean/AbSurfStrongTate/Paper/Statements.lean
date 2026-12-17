-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import AbSurfStrongTate.Proofs.MonodromyAndDet
import AbSurfStrongTate.Proofs.ConjugationPersistence
import AbSurfStrongTate.Proofs.GoursatPSL2
import AbSurfStrongTate.Proofs.RepEngines
import AbSurfStrongTate.Proofs.BrauerPoleDescent
import AbSurfStrongTate.Proofs.D4CycleObstruction
import AbSurfStrongTate.Proofs.AlternatingExclusion
import AbSurfStrongTate.Proofs.SylowDisjointness
import AbSurfStrongTate.Proofs.FittingHeight
import AbSurfStrongTate.Proofs.NonVacuityAndAssemblies

/-!
# Paper Statements for `AbSurfStrongTate`

Frozen statement targets (`13` substantive research-level declarations: `9` unconditional
pure-Mathlib core engines and `4` conditional paper-level main-theorem assemblies) for
Lake Comparator verification.
-/

public section

open scoped BigOperators Matrix commutatorElement

namespace AbSurfStrongTate

/-! ### Part 1: 9 Unconditional Pure-Mathlib Core Engines -/

/-- Sections 1.3 and 5.3: Uniqueness of tempered monodromy string multiplicities from the
semisimplified Weil support multiset (top-down peeling), and the cyclic block-shift
Frobenius determinant identity `det (I - X Φ(f, A)) = det (I - X^{f+1} A)`. -/
theorem sec_1_3_monodromy_and_cyclic_det :
    (∀ m₁ m₂ : ℕ →₀ ℕ,
      (∀ a ∈ m₁.support, 0 < a) →
      (∀ a ∈ m₂.support, 0 < a) →
      weilSupport m₁ = weilSupport m₂ → m₁ = m₂) ∧
    (∀ (R : Type*) [CommRing R] (f n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      Matrix.det ((1 : Matrix (Fin (f + 1) × Fin n) (Fin (f + 1) × Fin n) (Polynomial R)) -
        (Polynomial.X : Polynomial R) • (cyclicShiftMatrix f n A).map Polynomial.C) =
      Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) ^ (f + 1)) • A.map Polynomial.C)) :=
  sec_1_3_monodromy_and_cyclic_det_proved

/-- Section 2.1, Lemma 2.1, and Section 3.2: Conjugation-commutator persistence under
arbitrary totally real and abelian extensions (general normal products, exchanged-factor
persistence, root-group persistence, concrete perfection and persistence of `SL₂(K)` inside
`sl2WithConj K`, two preserved `SL₂(K)` planes inside `sl2WithConj K × sl2WithConj K`,
exchanged `SL₂(K)²` inside `ExchangedPair`, and `Sp₄(K)` inside `sp4WithConj K`), together
with the Section 2.1 canonical-lift Hasse bound and mod-`p` / mod-`q` root separation. -/
theorem lem_2_1_conjugation_persistence_and_local_lift :
    (∀ (G : Type*) [Group G] (c : G) (W : Subgroup G),
      (∀ g : G, g * c * g⁻¹ ∈ W) → conjProducts c ≤ W) ∧
    (∀ (G : Type*) [Group G] (P W H : Subgroup G) [Group.IsPerfect P],
      P ≤ W → ⁅W, W⁆ ≤ H → P ≤ H) ∧
    (∀ (G : Type*) [Group G] (c : G), c * c = 1 →
      ∀ (P Q : Subgroup G) [Group.IsPerfect P],
        (∀ x : G, x ∈ P ↔ c * x * c⁻¹ ∈ Q) →
        (∀ x ∈ P, ∀ y ∈ Q, Commute x y) →
        P ⊔ Q ≤ conjProducts c) ∧
    (∀ (G : Type*) [Group G] (c : G), c * c = 1 →
      ∀ (P : Subgroup G) (roots : Set G),
        P ≤ Subgroup.normalClosure roots →
        (∀ x ∈ roots, ∃ y : G, y * y = x ∧ c * y * c⁻¹ = y⁻¹) →
        P ≤ conjProducts c) ∧
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 → (∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1) →
      Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 2) K) ∧
      sl2InWithConj K ≤ conjProducts (sl2ConjElem K) ∧
      (sl2InWithConj K).prod (sl2InWithConj K) ≤
        conjProducts (sl2ConjElem K, sl2ConjElem K) ∧
      (SemidirectProduct.inl :
        (Matrix.SpecialLinearGroup (Fin 2) K × Matrix.SpecialLinearGroup (Fin 2) K) →*
        ExchangedPair (Matrix.SpecialLinearGroup (Fin 2) K)).range ≤
        conjProducts (exchangeInvolution (Matrix.SpecialLinearGroup (Fin 2) K))) ∧
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 → (∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1) →
      (antiSympInv4 K).1 * Matrix.J (Fin 2) K * (antiSympInv4 K).1ᵀ = -Matrix.J (Fin 2) K ∧
      Group.IsPerfect (Matrix.symplecticGroup (Fin 2) K) ∧
      sp4InWithConj K ≤ conjProducts (sp4ConjElem K)) ∧
    (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → 2 < p → p < q → p ^ 2 < q →
      (q : ZMod p) = -1 →
      ((0 : ℝ) < (p : ℝ) ∧ (p : ℝ) < 2 * Real.sqrt (q : ℝ)) ∧
      ((Polynomial.X ^ 2 - Polynomial.C (p : ZMod p) * Polynomial.X +
        Polynomial.C (q : ZMod p) : Polynomial (ZMod p)) =
        (Polynomial.X - 1) * (Polynomial.X + 1) ∧ (1 : ZMod p) ≠ -1) ∧
      ((p : ZMod q) ≠ 0 ∧ (p : ZMod q) ≠ -(p : ZMod q))) :=
  lem_2_1_conjugation_persistence_and_local_lift_proved

/-- Sections 2.2 and 3.2: Goursat's lemma for subdirect products, trivial projective centralizer
of `SL₂(K)` inside `GL₂(K)`, and full `SL₂(𝔽_q)²` joint image whenever two surjections onto
`SL₂(𝔽_q)` (`q ≥ 5` prime) are not intertwined by an automorphism of `PSL₂(𝔽_q)`. -/
theorem sec_2_2_goursat_psl2_joint_image :
    (∀ (G₁ G₂ : Type*) [Group G₁] [Group G₂] (H : Subgroup (G₁ × G₂)),
      Function.Surjective (MonoidHom.fst G₁ G₂ |>.comp H.subtype) →
      Function.Surjective (MonoidHom.snd G₁ G₂ |>.comp H.subtype) →
      let N₁ : Subgroup G₁ := H.comap (MonoidHom.inl G₁ G₂)
      let N₂ : Subgroup G₂ := H.comap (MonoidHom.inr G₁ G₂)
      ∃ (_ : N₁.Normal) (_ : N₂.Normal), Nonempty ((G₁ ⧸ N₁) ≃* (G₂ ⧸ N₂))) ∧
    (∀ (K : Type*) [Field K] (A : Matrix.GeneralLinearGroup (Fin 2) K),
      (∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
        ∃ c : K, A.1 * g.1 = c • (g.1 * A.1)) →
      ∃ c : K, A.1 = c • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
    (∀ (q : ℕ), Nat.Prime q → 5 ≤ q →
      ∀ (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ×
        Matrix.SpecialLinearGroup (Fin 2) (ZMod q))),
        Function.Surjective ((MonoidHom.fst _ _).comp H.subtype) →
        Function.Surjective ((MonoidHom.snd _ _).comp H.subtype) →
        H ≠ ⊤ →
        ∃ σ : PSL2 (ZMod q) ≃* PSL2 (ZMod q),
          ∀ p ∈ H, σ (QuotientGroup.mk p.1) = QuotientGroup.mk p.2) :=
  sec_2_2_goursat_psl2_joint_image_proved

/-- Sections 3.3, 4.2, 4.3, and 4.4: Independent-`SL₂²` eigenvalue avoidance forcing trivial
central character `χ = 1`, quaternionic Rosati orthogonal normalization with oddness and
unconditional trace recovery, absence of order-five elements in `PGL₂(ℚ(√(-d)))` and `GL₃(ℚ)`,
and exterior-square identities `∧²(s ⊗ M)` and `∧²(∧²_prim V) = Sym² V` with rank-2/3
splitting exclusion. -/
theorem sec_3_3_and_4_2_4_4_representation_engines :
    (∀ (K : Type*) [Field K] [Infinite K]
      (A₁ A₂ : Matrix.GeneralLinearGroup (Fin 2) K) (c : K),
      ∃ (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K),
        Matrix.det (c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) -
          kronecker2 (A₁.1 * g₁.1) (A₂.1 * g₂.1)) ≠ 0) ∧
    (∀ (d P : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      0 < lam → dᵀ * P * d = lam • P →
      ((Real.sqrt lam)⁻¹ • d)ᵀ * P * ((Real.sqrt lam)⁻¹ • d) = P) ∧
    (∀ (Q : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ),
      Q.det = -1 → Q * Q = s • 1 → 0 < s) ∧
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 →
      ∀ (d : Matrix.GeneralLinearGroup (Fin 2) K) (b lam_sqrt : K)
        (Q : Matrix (Fin 2) (Fin 2) K), lam_sqrt ≠ 0 →
        (b • Q).trace =
          (2 : K)⁻¹ * b * lam_sqrt *
            (kronecker2 d.inv (1 : Matrix (Fin 2) (Fin 2) K) *
              kronecker2 (lam_sqrt⁻¹ • d.1) Q).trace) ∧
    (∀ (d : ℕ), 0 < d → ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
      (∀ i j, IsImagQuadElem d (A i j)) → A.det ≠ 0 → A ^ 5 = c • 1 →
      ∃ μ : ℂ, A = μ • 1) ∧
    (∀ (B : Matrix (Fin 3) (Fin 3) ℚ), B ^ 5 = 1 → B = 1) ∧
    (∀ (R : Type*) [CommRing R] (α β u v : R),
      ext2Multiset [α * u, α * v, β * u, β * v] =
        (sym2Multiset [u, v]).map ((α * β) * ·) +
        (sym2Multiset [α, β]).map ((u * v) * ·)) ∧
    (∀ (K : Type*) [Field K] (a b : K), a ≠ 0 → b ≠ 0 →
      ext2Multiset [a * b, a * b⁻¹, a⁻¹ * b, a⁻¹ * b⁻¹, 1] =
        sym2Multiset [a, b, a⁻¹, b⁻¹]) ∧
    (∀ (K : Type*) [Field K] (w₁ w₂ w₃ w₄ w₅ : K), w₁ ≠ 0 → w₂ ≠ 0 →
      (1 : K) ∈ (ext2Multiset [w₁, w₂, w₃, w₄, w₅]).map ((w₁ * w₂)⁻¹ * ·)) :=
  sec_3_3_and_4_2_4_4_representation_engines_proved

/-- Section 5.4: Solvable quotient preservation under restriction to `U_J`, exact Frobenius
reciprocity for induced class functions, and signed integral Brauer pole-order identity. -/
theorem sec_5_4_galois_brauer_pole_descent :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (J : Subgroup G),
      Group.IsSolvable J → Group.IsSolvable (J.map (QuotientGroup.mk' N))) ∧
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G]
      (J : Subgroup G) [DecidablePred (· ∈ J)] [Fintype J]
      (χ : G → ℂ) (lam : J → ℂ),
      (∀ x g : G, χ (x * g * x⁻¹) = χ g) →
      groupInner χ (indClassFn J lam) = groupInner (fun y : J => χ y.1) lam) ∧
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G]
      (ι : Type*) [Fintype ι] (n : ι → ℤ)
      (J : ι → Subgroup G) [∀ i, DecidablePred (· ∈ J i)] [∀ i, Fintype (J i)]
      (lam : ∀ i, J i → ℂ) (χ : G → ℂ),
      (∀ x g : G, χ (x * g * x⁻¹) = χ g) →
      groupInner χ (fun g => ∑ i : ι, (n i : ℂ) * indClassFn (J i) (lam i) g) =
        ∑ i : ι, (n i : ℂ) * groupInner (fun y : J i => χ y.1) (lam i)) :=
  sec_5_4_galois_brauer_pole_descent_proved

/-- Section 5.5: Sharp `D₄` Cycle Lemma algebraic core and closed-form `b_N = 3` obstruction.
Proves scalar commutant and full `M₂(ℚ)` span of `D₄`, full 4-dimensional joint Hodge
cocharacter space for any `b_N ≤ 2` pair (both same-field inequivalent types and opposite
reflection classes), dimension `4 < 6` for the `b_N = 3` triple, equivalence of the full
`D₄`-orbit Hodge test with `w₁ = w₂ = -w₃ / 2`, exact generating polynomials
`Lefschetz = (1 + X²)⁶` and `Hodge = (1 + X²)⁶ + 4 X⁴ (1 + X²)²`, and exact degree counts
`19 / 28 / 19` vs `15 / 20 / 15` in degrees `4, 6, 8`. -/
theorem sec_5_5_d4_cycle_lemma_and_sharp_obstruction :
    (∀ A : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ g ∈ d4Group, A * g.1 = g.1 * A) → ∃ c : ℚ, A = c • 1) ∧
    (Submodule.span ℚ ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
      (d4Group : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ))) = ⊤) ∧
    (Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v2) } = ⊤) ∧
    (Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v3) } = ⊤) ∧
    (Module.finrank ℚ (Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v2, g.1.mulVec d4_v3) }) = 4) ∧
    (∀ m : TripleMonomial,
      isHodgeMono m ↔
        axisWeight m.1 = axisWeight m.2.1 ∧
        2 * (axisWeight m.1).1 + (diagWeight m.2.2).1 = 0 ∧
        2 * (axisWeight m.1).2 + (diagWeight m.2.2).2 = 0) ∧
    (degreePoly (monoCount isLefschetzMono) = (1 + Polynomial.X ^ 2) ^ 6) ∧
    (degreePoly (monoCount isHodgeMono) =
      (1 + Polynomial.X ^ 2) ^ 6 + 4 * Polynomial.X ^ 4 * (1 + Polynomial.X ^ 2) ^ 2) ∧
    (monoCount isHodgeMono 4 = 19 ∧ monoCount isLefschetzMono 4 = 15 ∧
      monoCount isHodgeMono 6 = 28 ∧ monoCount isLefschetzMono 6 = 20 ∧
      monoCount isHodgeMono 8 = 19 ∧ monoCount isLefschetzMono 8 = 15) :=
  sec_5_5_d4_cycle_lemma_and_sharp_obstruction_proved

/-- Section 6.2: Exclusion of large alternating sections `A_n` from finite quotients of joint
division fields. Proves section-free closure under subgroups, quotients, extensions, finite
products, and solvable groups; disjoint `r`-cycles inside `A_n`; elementary abelian `r`-rank
bound `≤ d` for finite `r`-subgroups of `GL_d(F)` (`r > d`, `r ≠ 0` in `F`); prime-power
congruence kernels are `p`-groups; and uniform threshold `n₀ ≥ 5` excluding `A_n` (`n ≥ n₀`)
from `GL_d(ℤ / p^{k+1} ℤ)` and all groups of order `≤ m`. -/
theorem sec_6_2_alternating_section_exclusion :
    (∀ (S : Type*) [Group S], IsSimpleGroup S → (¬ ∀ a b : S, a * b = b * a) →
      (∀ (G : Type*) [Group G] (H : Subgroup G), ¬ HasSection G S → ¬ HasSection H S) ∧
      (∀ (G Q : Type*) [Group G] [Group Q] (f : G →* Q),
        Function.Surjective f → ¬ HasSection G S → ¬ HasSection Q S) ∧
      (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
        ¬ HasSection N S → ¬ HasSection (G ⧸ N) S → ¬ HasSection G S) ∧
      (∀ (m : ℕ) (G : Fin m → Type*) [∀ i, Group (G i)],
        (∀ i, ¬ HasSection (G i) S) → ¬ HasSection (∀ i, G i) S) ∧
      (∀ (G : Type*) [Group G], Group.IsSolvable G → ¬ HasSection G S)) ∧
    (∀ (r d n : ℕ), Nat.Prime r → 2 < r → r * (d + 1) ≤ n →
      HasSection (alternatingGroup (Fin n)) (Multiplicative (Fin (d + 1) → ZMod r))) ∧
    (∀ (r d : ℕ) (F : Type*) [Field F], Nat.Prime r → d < r → (r : F) ≠ 0 →
      ∀ (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) F)),
        IsPGroup r P → Finite P →
        ¬ HasSection P (Multiplicative (Fin (d + 1) → ZMod r))) ∧
    (∀ (p k d : ℕ), Nat.Prime p →
      IsPGroup p (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)) :
        Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (k + 1))) →*
        Matrix.GeneralLinearGroup (Fin d) (ZMod p)).ker) ∧
    (∀ (d m : ℕ), 1 ≤ d → ∃ n₀ : ℕ, 5 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ (p k : ℕ), Nat.Prime p →
        ¬ HasSection (Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (k + 1))))
          (alternatingGroup (Fin n))) ∧
      (∀ (Q : Type*) [Group Q] [Fintype Q], Fintype.card Q ≤ m →
        ¬ HasSection Q (alternatingGroup (Fin n)))) :=
  sec_6_2_alternating_section_exclusion_proved

/-- Section 6.3, equation `(6.2)`: Sylow `2`-subgroups `H_i ≤ S_{n_i}` (`n_i ≥ 5`) have odd
index `> 1`, trivial normal core, and surjective sign; consequently any quotient of
`∏ S_{n_i}` having no `A_{n_i}` section kills every `A_{n_i}` factor and is surjected onto
by `∏ H_i` (yielding `Ω ∩ 𝒟 = ℚ`). -/
theorem sec_6_3_sylow2_disjointness :
    (∀ (n : ℕ), 5 ≤ n → ∀ (H : Sylow 2 (Equiv.Perm (Fin n))),
      Odd H.toSubgroup.index ∧ 1 < H.toSubgroup.index ∧
      Subgroup.normalCore H.toSubgroup = ⊥ ∧
      Function.Surjective (Equiv.Perm.sign.comp H.toSubgroup.subtype)) ∧
    (∀ (m : ℕ) (n : Fin m → ℕ), (∀ i, 5 ≤ n i) →
      ∀ (H : ∀ i, Sylow 2 (Equiv.Perm (Fin (n i))))
        (Q : Type*) [Group Q] (π : (∀ i, Equiv.Perm (Fin (n i))) →* Q),
        Function.Surjective π →
        (∀ i, ¬ HasSection Q (alternatingGroup (Fin (n i)))) →
        (∀ i (σ : alternatingGroup (Fin (n i))), π (Pi.mulSingle i σ.1) = 1) ∧
        (∀ q : Q, ∃ h : ∀ i, Equiv.Perm (Fin (n i)),
          (∀ i, h i ∈ (H i).toSubgroup) ∧ π h = q)) :=
  sec_6_3_sylow2_disjointness_proved

/-- Section 6.4, equations `(6.3)–(6.4)`: The augmentation semidirect product `G = V ⋊ Δ`
has faithful `Δ`-action, commutator saturation `V ≤ [G, G]`, trivial normal core and full
normal closure for `H' = Δ`, non-subnormality of `H'`, exact Fitting subgroup `Fit(G) = V`,
strict Fitting-height increase by `1`, unbounded solvable Fitting height by iteration, and
index `≤ 2` under adjoining a central involution for arbitrary subgroups of `C₂ × R`. -/
theorem sec_6_4_unbounded_fitting_height_semidirect :
    (∀ (Δ : Type*) [Group Δ] [Fintype Δ] (b : ℕ),
      2 ≤ Fintype.card Δ → Nat.Prime b → 2 < b → ¬ b ∣ Fintype.card Δ →
      Function.Injective (augAction b Δ) ∧
      augKernel b Δ ≤ commutator (AugSemidirect b Δ) ∧
      Subgroup.normalCore (augComplement b Δ) = ⊥ ∧
      Subgroup.normalClosure (augComplement b Δ : Set (AugSemidirect b Δ)) = ⊤ ∧
      (∀ K : Subgroup (AugSemidirect b Δ), IsSubnormal K → augComplement b Δ ≤ K → K = ⊤) ∧
      (∀ N : Subgroup (AugSemidirect b Δ), N.Normal → Group.IsNilpotent N → N ≤ augKernel b Δ) ∧
      (∀ k : ℕ, HasFittingHeightLE (AugSemidirect b Δ) (k + 1) ↔ HasFittingHeightLE Δ k) ∧
      (Group.IsSolvable Δ → Group.IsSolvable (AugSemidirect b Δ))) ∧
    (∀ k : ℕ, ∃ (Δ : Type) (_ : Group Δ) (_ : Fintype Δ),
      Group.IsSolvable Δ ∧ ¬ HasFittingHeightLE Δ k) ∧
    (∀ (R : Type*) [Group R] (K : Subgroup (Multiplicative (ZMod 2) × R)),
      (K.subgroupOf (K ⊔ (MonoidHom.inl (Multiplicative (ZMod 2)) R).range)).index ≤ 2) :=
  sec_6_4_unbounded_fitting_height_semidirect_proved

/-! ### Part 2: 4 Conditional Paper-Level Main-Theorem Assemblies -/

/-- Theorems A and B (Stable fields and nonregular `(0,0,1,1)` lifts): genuinely discharges
Lemma 2.1 persistence (`sp4WithConj`, `ExchangedPair`), Section 2.2 Goursat `SL₂²` joint
image, and Section 2.1 canonical-lift local arithmetic into the cited `[BCGP]`/`[BLGGT]`
interface to deduce parallel weight-two Siegel modularity and full-parameter isobaric
cohomology realizations over every cyclic tower `T / U`. -/
theorem thm_A_and_thm_B_stable_potential_automorphy_and_lifts
    (I : StableAutomorphyInterface) (L : I.InputList) (s : ℕ) (hs : 2 ≤ s) :
    let res := I.chooseStableField L s hs
    s ≤ res.2.card ∧
    ∀ (U : I.TotallyRealField), I.AdmissibleBase L res.1 res.2 U →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 7 < p ∧ p < q ∧ p ^ 2 < q ∧
        (q : ZMod p) = -1 ∧
        ((0 : ℝ) < (p : ℝ) ∧ (p : ℝ) < 2 * Real.sqrt (q : ℝ)) ∧
        ((p : ZMod q) ≠ 0 ∧ (p : ZMod q) ≠ -(p : ZMod q)) ∧
        (∀ ρ : I.OrdinaryLift L U p, I.IsSiegelModular ρ) ∧
        (∀ (T : I.CyclicTower U) (Y : I.SurfaceForm L U T), I.HasIsobaricRealization Y) :=
  thm_A_and_thm_B_assembly
    (fun K _ h2 ha => (lem_2_1_conjugation_persistence_and_local_lift.{0, 0, 0, 0, 0, 0}.2.2.2.2.2.1 K h2 ha).2.2)
    (fun K _ h2 ha => (lem_2_1_conjugation_persistence_and_local_lift.{0, 0, 0, 0, 0, 0}.2.2.2.2.1 K h2 ha).2.2.2)
    sec_2_2_goursat_psl2_joint_image.{0, 0, 0}.2.2
    lem_2_1_conjugation_persistence_and_local_lift.{0, 0, 0, 0, 0, 0}.2.2.2.2.2.2
    I L s hs

/-- Theorem C (Strong Tate conjecture for products and sharp `b_N ≤ 2` / `b_N = 3` boundary):
proves the unconditional analytic pole-order identity `poleOrderAtOne X r = ⟨cohomChar, twistChar⟩`
by applying Section 5.4 Frobenius reciprocity to the `[SeR]` Brauer decomposition, proves
strong Tate cycle equality whenever `b_N ≤ 2` by discharging the Section 5.5 pairwise `D₄`
full-torus spans into `[MZ]`/`[Lom]`/`[Com]`, and proves the sharp `b_N = 3` obstruction
`Hodge = (1 + X²)⁶ + 4 X⁴ (1 + X²)²` (`19/28/19` vs `15/20/15`). -/
theorem thm_C_strong_tate_products_and_sharp_d4 (I : StrongTateInterface) :
    (∀ (X : I.ProductVariety) (j : ℕ), I.HasMeromorphicFE X j) ∧
    (∀ (X : I.ProductVariety) (r : ℕ),
      I.poleOrderAtOne X r =
        @groupInner (I.BrauerGroup X r) (I.brauerFintype X r)
          (I.cohomChar X r) (I.twistChar X r)) ∧
    (∀ (X : I.ProductVariety) (r : ℕ), I.maxDihedralClasses X ≤ 2 →
      I.poleOrderAtOne X r = (I.algebraicCycleRank X r : ℂ)) ∧
    (degreePoly (monoCount isHodgeMono) =
      (1 + Polynomial.X ^ 2) ^ 6 + 4 * Polynomial.X ^ 4 * (1 + Polynomial.X ^ 2) ^ 2 ∧
      monoCount isHodgeMono 4 = 19 ∧ monoCount isLefschetzMono 4 = 15) :=
  thm_C_assembly I

/-- Theorem D (Universal odd-degree totally real tower): chains Section 6.2 alternating-section
exclusion (for extensions of groups of order `≤ baseDegree` by subquotients of finite products of
`GL_{dimBound}(ℤ / p^{k+1} ℤ)`) into Section 6.3 Sylow-2 disjointness to prove unconditionally
that every `A_{n_i}` factor vanishes and `∏ H_i` surjects onto any finite quotient `Q` of the
joint bounded-dimension division field (`Ω ∩ 𝒟 = ℚ`), together with finite local degrees and
eventual Theorems A–B for every finite input list. -/
theorem thm_D_universal_odd_degree_tower
    (I : StableAutomorphyInterface) (D : UniversalTowerInterface I) :
    (∀ ℓ : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, D.splitsEventually j ℓ) ∧
    (∃ j₀ : ℕ, ∀ (m : ℕ) (idx : Fin m → ℕ), (∀ i, j₀ ≤ idx i) →
      ∀ (H : ∀ i, Sylow 2 (Equiv.Perm (Fin (D.stageDegree (idx i)))))
        (t : ℕ) (p k : Fin t → ℕ), (∀ r, Nat.Prime (p r)) →
        ∀ (E : Type) [Group E] (N : Subgroup E) [N.Normal]
          (B : Type) [Group B] [Fintype B]
          (_ : HasSection (∀ r : Fin t, Matrix.GeneralLinearGroup (Fin D.dimBound) (ZMod (p r ^ (k r + 1)))) N)
          (_ : Nonempty ((E ⧸ N) ≃* B)),
          Fintype.card B ≤ D.baseDegree →
          ∀ (Q : Type) [Group Q] (ψ : E →* Q), Function.Surjective ψ →
            ∀ (π : (∀ i, Equiv.Perm (Fin (D.stageDegree (idx i)))) →* Q),
              Function.Surjective π →
              (∀ i (σ : alternatingGroup (Fin (D.stageDegree (idx i)))), π (Pi.mulSingle i σ.1) = 1) ∧
              (∀ q : Q, ∃ h : ∀ i, Equiv.Perm (Fin (D.stageDegree (idx i))),
                (∀ i, h i ∈ (H i).toSubgroup) ∧ π h = q)) ∧
    (∀ (L : I.InputList) (h : ℕ) (hh : 2 ≤ h) (j₁ : ℕ),
      ∃ j ≥ j₁, D.stageCovers j L h ∧
        ∃ U : I.TotallyRealField, I.AdmissibleBase L
          (I.chooseStableField L h hh).1 (I.chooseStableField L h hh).2 U ∧
          ∀ (T : I.CyclicTower U) (Y : I.SurfaceForm L U T), I.HasIsobaricRealization Y) :=
  thm_D_assembly I D
    ⟨fun S _ hS hnonab =>
      ⟨(sec_6_2_alternating_section_exclusion.{0, 0, 0, 0, 0, 0, 0, 0, 0}.1 S hS hnonab).2.1,
       (sec_6_2_alternating_section_exclusion.{0, 0, 0, 0, 0, 0, 0, 0, 0}.1 S hS hnonab).2.2.1,
       (sec_6_2_alternating_section_exclusion.{0, 0, 0, 0, 0, 0, 0, 0, 0}.1 S hS hnonab).2.2.2.1⟩,
     sec_6_2_alternating_section_exclusion.{0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2⟩
    sec_6_3_sylow2_disjointness.2
    (fun L s hs U hU =>
      let ⟨_, _, _, _, _, _, _, _, _, _, _, hcoh⟩ :=
        (thm_A_and_thm_B_stable_potential_automorphy_and_lifts I L s hs).2 U hU
      hcoh)

/-- Proposition 6.4 (Mixed-signature non-normal non-cyclic-tower solvable extensions of
unbounded Fitting height): chains Section 6.4 augmentation semidirect products, unbounded
Fitting height, and central-involution index `≤ 2` bound into the cited `[FeL]` realization
interface to yield non-normal, non-subnormal solvable extensions of arbitrarily high Fitting
height over `U` on every intermediate field of which automorphy holds. -/
theorem prop_6_4_mixed_signature_unbounded_fitting_height
    (I : StableAutomorphyInterface) (M : MixedSolvableInterface I) :
    (∀ k : ℕ, ∃ (Δ : Type) (_ : Group Δ) (_ : Fintype Δ) (b : ℕ)
      (hcard : 2 ≤ Fintype.card Δ) (hsolv : Group.IsSolvable Δ)
      (hb : Nat.Prime b) (hb2 : 2 < b) (hcop : ¬ b ∣ Fintype.card Δ),
      ¬ HasFittingHeightLE Δ k ∧
      M.realizesAugSemidirect Δ hcard hsolv b hb hb2 hcop ∧
      Subgroup.normalCore (augComplement b Δ) = ⊥ ∧
      (∀ K : Subgroup (AugSemidirect b Δ), IsSubnormal K → augComplement b Δ ≤ K → K = ⊤)) ∧
    (∀ Z : M.IntermediateField, M.HasIntermediateAutomorphy Z) :=
  prop_6_4_assembly I M
    (fun Δ _ _ b hc hb hb2 hcop =>
      let h := sec_6_4_unbounded_fitting_height_semidirect.{0, 0}.1 Δ b hc hb hb2 hcop
      ⟨h.2.2.1, h.2.2.2.2.1⟩)
    sec_6_4_unbounded_fitting_height_semidirect.{0, 0}.2.1
    sec_6_4_unbounded_fitting_height_semidirect.{0, 0}.2.2
    (fun L s hs U hU =>
      let ⟨_, _, _, _, _, _, _, _, _, _, _, hcoh⟩ :=
        (thm_A_and_thm_B_stable_potential_automorphy_and_lifts I L s hs).2 U hU
      hcoh)

end AbSurfStrongTate
