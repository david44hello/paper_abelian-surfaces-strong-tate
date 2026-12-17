-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic

/-!
# Proofs for Section 5.4 (`BrauerPoleDescent`)

Unconditional proofs of solvable quotient preservation under restriction to `U_J`,
exact Frobenius reciprocity for `groupInner` / `indClassFn`, and the signed integral
Brauer pole-order identity.
-/

public section

open scoped BigOperators

namespace AbSurfStrongTate

theorem solvable_quotient_map {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (J : Subgroup G) (hJ : Group.IsSolvable J) :
    Group.IsSolvable (J.map (QuotientGroup.mk' N)) := by
  let f : J →* J.map (QuotientGroup.mk' N) :=
    (QuotientGroup.mk' N).subgroupMap J
  have hf : Function.Surjective f := by
    intro ⟨y, hy⟩
    rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact Group.isSolvable_of_surjective hf

theorem frobenius_reciprocity_inner {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (J : Subgroup G) [DecidablePred (· ∈ J)] [Fintype J]
    (χ : G → ℂ) (lam : J → ℂ)
    (hχ : ∀ x g : G, χ (x * g * x⁻¹) = χ g) :
    groupInner χ (indClassFn J lam) = groupInner (fun y : J => χ y.1) lam := by
  unfold groupInner indClassFn
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [star_mul', star_div₀, star_one, star_natCast, star_sum]
  have hinner :
      (∑ g : G, χ g * (1 / (Fintype.card J : ℂ) *
        ∑ x : G, star (if h : x * g * x⁻¹ ∈ J then lam ⟨x * g * x⁻¹, h⟩ else 0))) =
      (1 / (Fintype.card J : ℂ)) *
        ∑ x : G, ∑ g : G,
          χ g * star (if h : x * g * x⁻¹ ∈ J then lam ⟨x * g * x⁻¹, h⟩ else 0) := by
    rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext g
      rw [← mul_assoc, mul_comm (χ g), mul_assoc, Finset.mul_sum]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  rw [hinner]
  have hreindex : ∀ x : G,
      (∑ g : G, χ g * star (if h : x * g * x⁻¹ ∈ J then lam ⟨x * g * x⁻¹, h⟩ else 0)) =
      ∑ y : J, χ y.1 * star (lam y) := by
    intro x
    let e : G ≃ G :=
      { toFun := fun g => x * g * x⁻¹
        invFun := fun h => x⁻¹ * h * x
        left_inv := fun g => by group
        right_inv := fun h => by group }
    have h1 :
        (∑ g : G, χ g * star (if h : x * g * x⁻¹ ∈ J then lam ⟨x * g * x⁻¹, h⟩ else 0)) =
        ∑ h : G, χ h * star (if hh : h ∈ J then lam ⟨h, hh⟩ else 0) := by
      refine Fintype.sum_equiv e _ _ fun g => ?_
      simp only [e, Equiv.coe_fn_mk]
      rw [hχ x g]
    rw [h1]
    have h2 :
        (∑ h : G, χ h * star (if hh : h ∈ J then lam ⟨h, hh⟩ else 0)) =
        ∑ h ∈ Finset.univ.filter (· ∈ J),
          if hh : h ∈ J then χ h * star (lam ⟨h, hh⟩) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs <;> simp
    rw [h2]
    refine Finset.sum_nbij' (fun h => if hh : h ∈ J then ⟨h, hh⟩ else (1 : J))
      (fun y => y.1) ?_ ?_ ?_ ?_ ?_
    · intro h _
      exact Finset.mem_univ _
    · intro y _
      simp [y.2]
    · intro h hh
      have hJ : h ∈ J := (Finset.mem_filter.mp hh).2
      simp [hJ]
    · intro y _
      simp [y.2]
    · intro h hh
      have hJ : h ∈ J := (Finset.mem_filter.mp hh).2
      simp [hJ]
  simp_rw [hreindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hGne]

theorem brauer_signed_pole_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (J : ι → Subgroup G) [∀ i, DecidablePred (· ∈ J i)] [∀ i, Fintype (J i)]
    (lam : ∀ i, J i → ℂ) (χ : G → ℂ)
    (hχ : ∀ x g : G, χ (x * g * x⁻¹) = χ g) :
    groupInner χ (fun g => ∑ i : ι, (n i : ℂ) * indClassFn (J i) (lam i) g) =
      ∑ i : ι, (n i : ℂ) * groupInner (fun y : J i => χ y.1) (lam i) := by
  have hlin :
      groupInner χ (fun g => ∑ i : ι, (n i : ℂ) * indClassFn (J i) (lam i) g) =
      ∑ i : ι, (n i : ℂ) * groupInner χ (indClassFn (J i) (lam i)) := by
    unfold groupInner
    simp only [star_sum, star_mul', star_intCast]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hlin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frobenius_reciprocity_inner (J i) χ (lam i) hχ]

theorem sec_5_4_galois_brauer_pole_descent_proved :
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
  ⟨fun _ _ N _ J hJ => solvable_quotient_map N J hJ,
   fun _ _ _ _ J _ _ χ lam hχ => frobenius_reciprocity_inner J χ lam hχ,
   fun _ _ _ _ _ _ n J _ _ lam χ hχ => brauer_signed_pole_sum n J lam χ hχ⟩

end AbSurfStrongTate
