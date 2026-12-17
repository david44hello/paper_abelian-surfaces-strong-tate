-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
public import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.FieldTheory.LinearDisjoint
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.Algebra.Group.ConjFinite
import Mathlib.Tactic.Tauto

/-! Choosing prime lists in successively larger normal closures and excluding
shared Galois subextensions by complete splitting at class representatives. -/

public section
namespace AbSurfStrongTateTauCeti
open NumberField NumberField.Chebotarev TauCeti.NumberField
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField IntermediateField symmDiff

section Density

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- Removing an exceptional set of density zero does not diminish the density
of the selected Frobenius class. -/
theorem filteredChebotarev (C : ConjClasses Gal(L/K))
    (bad : Set (HeightOneSpectrum (𝓞 K))) (hb : NumberField.Set.HasDirichletDensity bad 0) :
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L C \ bad)
      ((Nat.card C.carrier : ℝ) / Nat.card Gal(L/K)) ∧
    (frobeniusPrimeSet K L C \ bad).Infinite := by
  have h : NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L C \ bad)
      ((Nat.card C.carrier : ℝ) / Nat.card Gal(L/K)) := by
    apply (hasDirichletDensity_frobeniusPrimeSet K L C).of_symmDiff
    apply hb.zero_of_subset
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_sdiff] at hx
    tauto
  exact ⟨h,h.infinite (C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))⟩

/-- The norm can be forced beyond any bound after discarding the exceptional set. -/
theorem freshFrobenius (C : ConjClasses Gal(L/K))
    (bad : Set (HeightOneSpectrum (𝓞 K))) (hb : NumberField.Set.HasDirichletDensity bad 0)
    (N : ℕ) : ∃ v ∈ frobeniusPrimeSet K L C, v ∉ bad ∧ N < Ideal.absNorm v.asIdeal := by
  by_contra! hn
  apply (filteredChebotarev C bad hb).2
  exact (Northcott.finite_le (h := fun v : HeightOneSpectrum (𝓞 K) => Ideal.absNorm v.asIdeal)
    N).subset (fun v hv => hn v hv.1 hv.2)

end Density

section Rational

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- A conjugation class in the Galois closure gives complete splitting over
every totally real intermediate, including nonnormal ones. -/
theorem splitAllReal (w : InfinitePlace L) (hw : w.IsRamified ℚ)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∈ frobeniusPrimeSet ℚ L
      (ConjClasses.mk (complexConjugationAt ℚ w hw)))
    (E : IntermediateField ℚ L) [IsTotallyReal E] :
    (v.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
  let M := IntermediateField.normalClosure ℚ E L
  let c := complexConjugationAt ℚ w hw
  have hf : M ≤ IntermediateField.fixedField (Subgroup.zpowers c) := by
    rw [normalClosure_le_iff]
    intro f
    rw [IntermediateField.le_iff_le, Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x,rfl⟩
    apply w.embedding.injective
    rw [(isConj_complexConjugationAt ℚ w hw).eq]
    have hr := IsTotallyReal.complexEmbedding_isReal (w.embedding.comp f.toRingHom)
    exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp hr) x
  have hc : AlgEquiv.restrictNormalHom M c = 1 := by
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
    exact (IntermediateField.le_iff_le _ _).mp hf (Subgroup.mem_zpowers c)
  have he := frobeniusPrimeSet_subset_map_restrictNormalHom (M := M) _ hv
  rw [ConjClasses.map_mk, hc, ← ConjClasses.one_eq_mk_one] at he
  exact (Ideal.ncard_primesOver_normalClosure_eq_finrank_iff v.asIdeal E).mp
    (mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp he)

/-- The norm of this arithmetic Frobenius acts by inversion on each
prescribed group of roots of unity in the same normal closure. -/
theorem conjugationCongruence (w : InfinitePlace L) (hw : w.IsRamified ℚ)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∈ frobeniusPrimeSet ℚ L
      (ConjClasses.mk (complexConjugationAt ℚ w hw)))
    (p : ℕ) [NeZero p] {ζ : L} (hz : IsPrimitiveRoot ζ p)
    (h : p < Ideal.absNorm v.asIdeal) : (Ideal.absNorm v.asIdeal : ZMod p) = -1 := by
  obtain ⟨Q,hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have : Q.1.LiesOver v.asIdeal := Q.2.2
  have hmem : (p : 𝓞 ℚ) ∉ v.asIdeal :=
    fun h' => Nat.not_dvd_of_pos_of_lt (NeZero.pos p) h
      ((Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mp h')
  rw [← hQ.autToPow_eq_absNorm hz v hmem Q.1, hz.autToPow_complexConjugationAt w hw]
  rfl

end Rational

section Successive

/-- Enough primes for a list whose joint closure, bad set and lower bound
may all change after each choice. A fixed closure need not contain roots of
unity of orders not yet selected. All earlier primes are treated at once. -/
theorem successivePrimes
    (L : Finset ℕ → Type*) [∀ S, Field (L S)] [∀ S, NumberField (L S)]
    [∀ S, IsGalois ℚ (L S)]
    (w : ∀ S, InfinitePlace (L S)) (hw : ∀ S, (w S).IsRamified ℚ)
    (roots : ∀ S, ∀ p ∈ S, Nat.Prime p → ∃ ζ : L S, IsPrimitiveRoot ζ p)
    (good : Finset ℕ → Set (HeightOneSpectrum (𝓞 ℚ)))
    (hd : ∀ S, NumberField.Set.HasDirichletDensity (good S) 1)
    (bound : Finset ℕ → ℕ) (s : ℕ) :
    ∃ T : Finset ℕ, T.card = s ∧ ∀ q ∈ T,
      let S := T.filter (· < q)
      q.Prime ∧ 7 < q ∧ bound S < q ∧
      (∀ p ∈ S, p ^ 2 < q ∧ (q : ZMod p) = -1) ∧
      ∃ v ∈ good S, Ideal.absNorm v.asIdeal = q ∧
        v ∈ frobeniusPrimeSet ℚ (L S) (ConjClasses.mk (complexConjugationAt ℚ (w S) (hw S))) ∧
        ∀ E : IntermediateField ℚ (L S), IsTotallyReal E →
          (v.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
  induction s with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ s ih =>
    obtain ⟨T,hcard,hT⟩ := ih
    have hb : NumberField.Set.HasDirichletDensity (good T)ᶜ 0 := by
      simpa using (hd T).compl
    obtain ⟨v,hv,hgood,hgt⟩ := freshFrobenius
      (ConjClasses.mk (complexConjugationAt ℚ (w T) (hw T))) _ hb
      (max (max 7 (bound T)) (T.sup (fun p => p^2)))
    let q := Ideal.absNorm v.asIdeal
    have hq : q.Prime := by
      unfold q
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    have hsq (p : ℕ) (hp : p ∈ T) : p ^ 2 < q :=
      (Finset.le_sup (f := fun x : ℕ => x^2) hp).trans_lt ((le_max_right _ _).trans_lt hgt)
    have hlt (p : ℕ) (hp : p ∈ T) : p < q :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans_lt (hsq p hp)
    have hn : q ∉ T := fun h => lt_irrefl q (hlt q h)
    refine ⟨insert q T, by rw [Finset.card_insert_of_notMem hn, hcard], ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · have hfilter : (insert q T).filter (· < q) = T := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h,hp⟩ => h.resolve_left hp.ne,fun hp => ⟨Or.inr hp, hlt p hp⟩⟩
      rw [hfilter]
      have hlow : max 7 (bound T) < q := (le_max_left _ _).trans_lt hgt
      refine ⟨hq,(max_lt_iff.mp hlow).1,(max_lt_iff.mp hlow).2,?_,
        v,not_not.mp hgood,rfl,hv,fun E _ => splitAllReal _ _ hv E⟩
      intro p hp
      have hp' := (hT p hp).1
      have : NeZero p := ⟨hp'.ne_zero⟩
      obtain ⟨ζ,hz⟩ := roots T p hp hp'
      exact ⟨hsq p hp, conjugationCongruence _ _ hv p hz (hlt p hp)⟩
    · rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (hlt t ht).le)]
      exact hT t ht

end Successive


section Avoidance

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- Finitely many primes of arbitrarily large norm test every conjugacy class. -/
theorem classMarkers (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (N : ℕ) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ s, N < Ideal.absNorm v.asIdeal) ∧
      ∀ σ : Gal(L/K), ∃ v ∈ s, v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) := by
  classical
  choose v hv using fun σ : Gal(L/K) =>
    freshFrobenius (ConjClasses.mk σ) ∅ NumberField.Set.hasDirichletDensity_empty N
  refine ⟨Finset.univ.image v, ?_, fun σ => ⟨v σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ),
    (hv σ).1⟩⟩
  intro x hx
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
  exact (hv σ).2.2

private theorem identityOfSplit {D : Type*} [Field D] [NumberField D] [Algebra K D]
    [Algebra D L] [IsScalarTower K D L] [IsGalois K D]
    (h : ∀ σ : Gal(L/K), ∃ v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ),
      v ∈ frobeniusPrimeSet K D 1) (τ : Gal(D/K)) : τ = 1 := by
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
  obtain ⟨v,hv,h1⟩ := h σ
  have h2 := frobeniusPrimeSet_subset_map_restrictNormalHom (M := D) _ hv
  rw [ConjClasses.map_mk] at h2
  have he : ConjClasses.mk (AlgEquiv.restrictNormalHom D σ) = 1 := by
    by_contra hh
    exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hh) h2 h1
  rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at he
  simpa using he

/-- For a prior Galois compositum A, forcing all the selected primes to split
in a new Galois field B ensures linear disjointness, without a common
Galois-closure assumption on the ambient field. -/
theorem splittingForcesDisjoint {E : Type*} [Field E] [Algebra K E]
    (A B : IntermediateField K E) [NumberField A] [NumberField B]
    [IsGalois K A] [IsGalois K B] (s : Finset (HeightOneSpectrum (𝓞 K)))
    (ha : ∀ σ : Gal(A/K), ∃ v ∈ s, v ∈ frobeniusPrimeSet K A (ConjClasses.mk σ))
    (hb : ∀ v ∈ s, (v.asIdeal.primesOver (𝓞 B)).ncard = Module.finrank K B) :
    A ⊓ B = ⊥ ∧ A.LinearDisjoint B := by
  let D := A ⊓ B
  let := (IntermediateField.inclusion (show D ≤ A from inf_le_left)).toAlgebra
  let := (IntermediateField.inclusion (show D ≤ B from inf_le_right)).toAlgebra
  have : IsScalarTower K D A := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K D B := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional K D := FiniteDimensional.of_injective
    (IntermediateField.inclusion (show D ≤ A from inf_le_left)).toLinearMap
    (IntermediateField.inclusion (show D ≤ A from inf_le_left)).injective
  have : NumberField D := NumberField.of_module_finite K D
  have : IsGalois K D := { }
  have hin (σ : Gal(A/K)) : ∃ v ∈ frobeniusPrimeSet K A (ConjClasses.mk σ),
      v ∈ frobeniusPrimeSet K D 1 := by
    obtain ⟨v,hv,hσ⟩ := ha σ
    have h1 : v ∈ frobeniusPrimeSet K B 1 :=
      mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mpr (hb _ hv)
    have h2 := frobeniusPrimeSet_subset_map_restrictNormalHom (M := D) _ h1
    refine ⟨v,hσ,?_⟩
    simpa only [ConjClasses.one_eq_mk_one, ConjClasses.map_mk, map_one] using h2
  have hbot : D = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp
      ((IsGalois.mem_bot_iff_fixed (F := K) (⟨x,hx⟩ : D)).mpr
        (fun τ => by rw [identityOfSplit hin τ]; rfl))
    exact IntermediateField.mem_bot.mpr ⟨a, congrArg Subtype.val ha⟩
  exact ⟨hbot,IntermediateField.LinearDisjoint.iff_inf_eq_bot.mpr hbot⟩

end Avoidance
end AbSurfStrongTateTauCeti
