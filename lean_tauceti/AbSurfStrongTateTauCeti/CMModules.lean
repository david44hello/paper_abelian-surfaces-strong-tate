-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Basic

/-! Pairwise surjectivity for the simple cocharacter modules in the cycle argument. -/

public section
namespace AbSurfStrongTateTauCeti

/-- A submodule of a finite product of simple modules fills the product if
it projects onto each factor and each pair, provided no three distinct
indices carry isomorphic modules. The pair condition is given in the
equivalent form that one coordinate can be prescribed with the other zero. -/
theorem pairwiseFull {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)] [∀ i, Module.Finite R (V i)]
    (hmax : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k →
      Nonempty (V i ≃ₗ[R] V j) → Nonempty (V i ≃ₗ[R] V k) → False)
    (W : Submodule R (∀ i, V i))
    (hpair : ∀ i j : ι, ∀ x : V i, ∃ v ∈ W, v i = x ∧ (i ≠ j → v j = 0)) :
    W = ⊤ := by
  classical
  rcases eq_top_or_exists_le_coatom W with h|⟨U,hU,hWU⟩
  · exact h
  have : IsSimpleModule R ((∀ i, V i) ⧸ U) := isSimpleModule_iff_isCoatom.mpr hU
  let f := U.mkQ
  let a := fun i => f.comp (LinearMap.single R V i)
  have hsum (v : ∀ i, V i) : ∑ i, a i (v i) = f v := by
    simp only [a, LinearMap.comp_apply, LinearMap.single_apply, ← map_sum,
      LinearMap.sum_single_apply]
  have htype (i j : ι) (hi : a i ≠ 0) (hj : a j ≠ 0) : Nonempty (V i ≃ₗ[R] V j) :=
    ⟨(LinearEquiv.ofBijective (a i) (LinearMap.bijective_of_ne_zero hi)).trans
      (LinearEquiv.ofBijective (a j) (LinearMap.bijective_of_ne_zero hj)).symm⟩
  have hz (i : ι) : a i = 0 := by
    by_contra hi
    obtain ⟨j,hj⟩ : ∃ j, ∀ k : ι, k ≠ i → a k ≠ 0 → j = k := by
      by_cases h : ∃ j, j ≠ i ∧ a j ≠ 0
      · obtain ⟨j,hji,hj⟩ := h
        exact ⟨j, fun k hki hk => by
          by_contra hjk
          exact hmax i j k hji.symm hki.symm hjk (htype i j hi hj) (htype i k hi hk)⟩
      · exact ⟨i, fun k hki hk => (h ⟨k,hki,hk⟩).elim⟩
    apply hi
    ext x
    obtain ⟨v,hv,hx,hjv⟩ := hpair i j x
    have he := hsum v
    rw [Finset.sum_eq_single i, hx] at he
    · exact he.trans (Submodule.Quotient.mk_eq_zero U |>.mpr (hWU hv))
    · intro k _ hki
      by_cases hk : a k = 0
      · simp [hk]
      · subst_vars
        have heq := hj k hki hk
        rw [← heq, hjv (by exact heq ▸ hki.symm), map_zero]
    · simp
  apply (hU.1 ?_).elim
  apply top_unique
  intro v _
  rw [← Submodule.Quotient.mk_eq_zero]
  change f v = 0
  rw [← hsum]
  simp [hz]

end AbSurfStrongTateTauCeti
