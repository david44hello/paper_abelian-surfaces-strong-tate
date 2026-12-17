-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Group

/-! Augmentation semidirect products and solvable groups of unbounded Fitting height. -/

public section
namespace AbSurfStrongTate
namespace Augmentation

open SemidirectProduct Subgroup
open scoped commutatorElement

variable {b : ℕ} {Δ : Type*} [Group Δ] [Fintype Δ]

private abbrev V (b : ℕ) (Δ : Type*) [Fintype Δ] := Multiplicative (AugMod b Δ)

private theorem faith (hb : b.Prime) (hc : ¬ b ∣ Fintype.card Δ) :
    Function.Injective (augAction b Δ) := by
  classical
  have : Fact b.Prime := ⟨hb⟩
  have hn : (Fintype.card Δ : ZMod b) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hc
  let c := (Fintype.card Δ : ZMod b)⁻¹
  let v : V b Δ := Multiplicative.ofAdd
    ⟨fun x => (if x = 1 then 1 else 0) - c, by
      change ∑ x : Δ, ((if x = 1 then (1 : ZMod b) else 0) - c) = 0
      simp [Finset.sum_sub_distrib, nsmul_eq_mul, c, hn]⟩
  intro x y h
  have he := congrArg (fun f : MulAut (V b Δ) => (f v).toAdd.1 x) h
  change ((if x⁻¹ * x = 1 then (1 : ZMod b) else 0) - c) =
    ((if y⁻¹ * x = 1 then 1 else 0) - c) at he
  by_contra hne
  simp [inv_mul_eq_one, Ne.symm hne] at he

omit [Group Δ] in
private theorem exponent (v : V b Δ) : v ^ b = 1 := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext x
  change b • v.toAdd.1 x = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem normOne (v : V b Δ) : (∏ g : Δ, augAction b Δ g v) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  apply Subtype.ext
  funext x
  rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  change (∑ g : Δ, v.toAdd.1 (g⁻¹ * x)) = 0
  exact (Fintype.sum_equiv ((Equiv.inv Δ).trans (Equiv.mulRight x))
    (fun g => v.toAdd.1 (g⁻¹ * x)) v.toAdd.1 (fun _ => rfl)).trans v.toAdd.2

private theorem saturation (hb : b.Prime) (hc : ¬ b ∣ Fintype.card Δ)
    (H : Subgroup (AugSemidirect b Δ))
    (hH : ∀ g : Δ, ∀ v : V b Δ, ⁅(inr g : AugSemidirect b Δ), inl v⁆ ∈ H) :
    augKernel b Δ ≤ H := by
  rintro _ ⟨v,rfl⟩
  have hm (g : Δ) : (inl (augAction b Δ g v * v⁻¹) : AugSemidirect b Δ) ∈ H := by
    rw [map_mul, inl_aut, map_inv, map_inv]
    exact hH g v
  have hp : (∏ g : Δ, augAction b Δ g v * v⁻¹) ∈
      H.comap (inl : V b Δ →* AugSemidirect b Δ) :=
    Subgroup.prod_mem _ (fun i _ => hm i)
  rw [Finset.prod_mul_distrib, normOne, one_mul, Finset.prod_const, Finset.card_univ,
    inv_pow, Subgroup.inv_mem_iff] at hp
  have hcop := (hb.coprime_iff_not_dvd.mpr hc).symm.of_dvd_right
    (orderOf_dvd_of_pow_eq_one (exponent v))
  obtain ⟨n,hn⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hn]
  exact (H.comap (inl : V b Δ →* AugSemidirect b Δ)).pow_mem hp n

private theorem closureTop (hb : b.Prime) (hc : ¬ b ∣ Fintype.card Δ) :
    normalClosure (augComplement b Δ : Set (AugSemidirect b Δ)) = ⊤ := by
  let H := normalClosure (augComplement b Δ : Set (AugSemidirect b Δ))
  have hi (g : Δ) : (inr g : AugSemidirect b Δ) ∈ H := subset_normalClosure ⟨g, rfl⟩
  have hv : augKernel b Δ ≤ H := by
    apply saturation hb hc
    intro g v
    exact Subgroup.commutator_le_left H ⊤
      (Subgroup.commutator_mem_commutator (hi g) (Subgroup.mem_top _))
  apply top_unique
  intro x _
  rw [← inl_left_mul_inr_right x]
  exact H.mul_mem (hv ⟨x.left,rfl⟩) (hi _)

private theorem noSubnormal {G : Type*} [Group G] (H : Subgroup G)
    (ht : normalClosure (H : Set G) = ⊤)
    (K : Subgroup G) (hK : IsSubnormal K) (hle : H ≤ K) : K = ⊤ := by
  induction hK with
  | top => rfl
  | @step A B _ hab hnormal ih =>
    have hb := ih (hle.trans hab)
    subst B
    have : A.Normal := ⟨fun x hx g => hnormal g (mem_top _) x hx⟩
    exact top_unique (ht ▸ (normalClosure_le_normal (N := A) hle))

private theorem rightOne (x : AugSemidirect b Δ)
    (hf : Function.Injective (augAction b Δ))
    (hx : ∀ v : V b Δ, Commute x (inl v)) : rightHom x = 1 := by
  apply hf
  rw [map_one]
  apply MulEquiv.ext
  intro v
  have h := congrArg SemidirectProduct.left (hx v).eq
  simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] at h
  rw [mul_comm v] at h
  exact mul_left_cancel h

private theorem core (hb : b.Prime) (hc : ¬ b ∣ Fintype.card Δ) :
    normalCore (augComplement b Δ) = ⊥ := by
  apply bot_unique
  intro x hx
  have he : rightHom x = 1 := by
    apply rightOne x (faith hb hc)
    intro v
    rw [← commutatorElement_eq_one_iff_commute]
    have hmem := Subgroup.commutator_le_left (augComplement b Δ).normalCore ⊤
      (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top (inl v)))
    obtain ⟨g,hg⟩ := (augComplement b Δ).normalCore_le hmem
    have hh := congrArg rightHom hg
    simp [map_commutatorElement] at hh
    rw [← hg, hh, map_one]
  obtain ⟨g,hg⟩ := (augComplement b Δ).normalCore_le hx
  rw [← hg, rightHom_inr] at he
  rw [← hg, he, map_one]
  exact Subgroup.one_mem _

private theorem inKernelPow {x : AugSemidirect b Δ} (h : rightHom x = 1) : x ^ b = 1 := by
  have hm : x ∈ (rightHom : AugSemidirect b Δ →* Δ).ker := MonoidHom.mem_ker.mpr h
  rw [← range_inl_eq_ker_rightHom] at hm
  obtain ⟨v,rfl⟩ := hm
  rw [← map_pow, exponent, map_one]

/-- In a nilpotent normal subgroup, an element of order prime to b must centralize
every translation. Its commutator with a translation belongs to the subgroup and
has order dividing b, so it commutes with the element and is trivial. -/
private theorem centralizes (N : Subgroup (AugSemidirect b Δ)) [N.Normal]
    [Group.IsNilpotent N] (x : AugSemidirect b Δ) (hx : x ∈ N)
    (hcop : (orderOf x).Coprime b) (v : V b Δ) :
    Commute x (inl v) := by
  let y := (inl v : AugSemidirect b Δ)
  have hm : ⁅x,y⁆ ∈ N := Subgroup.commutator_le_left N ⊤
    (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top _))
  have hd : orderOf ⁅x,y⁆ ∣ b := orderOf_dvd_of_pow_eq_one (inKernelPow (by
    simp [map_commutatorElement, y]))
  have h : Commute (⟨x,hx⟩ : N) (⟨⁅x,y⁆,hm⟩ : N) := by
    apply Group.IsNilpotent.commute_of_orderOf_coprime
    rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe]
    exact hcop.of_dvd_right hd
  have hc : Commute x ⁅x,y⁆ := congrArg Subtype.val h.eq
  have h1 : orderOf ⁅x,y⁆ ∣ orderOf x := orderOf_dvd_of_pow_eq_one (by
    rw [hc.commutatorElement_pow_left, pow_orderOf_eq_one, commutatorElement_one_left])
  rw [← commutatorElement_eq_one_iff_commute, ← orderOf_eq_one_iff, ← Nat.dvd_one,
    ← hcop.gcd_eq_one]
  exact Nat.dvd_gcd h1 hd

private theorem fitting (hb : b.Prime) (hc : ¬ b ∣ Fintype.card Δ)
    (N : Subgroup (AugSemidirect b Δ)) (hn : N.Normal) (hN : Group.IsNilpotent N) :
    N ≤ augKernel b Δ := by
  intro x hx
  have hcop := hb.coprime_iff_not_dvd.mpr hc
  have hd : orderOf (x ^ b) ∣ Fintype.card Δ := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, mul_comm, pow_mul]
    exact inKernelPow (by rw [map_pow, pow_card_eq_one])
  have hr := rightOne (x ^ b) (faith hb hc)
    (centralizes N _ (N.pow_mem hx b) (hcop.symm.of_dvd_left hd))
  rw [map_pow] at hr
  unfold augKernel
  rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← orderOf_eq_one_iff,
    ← Nat.dvd_one, ← hcop.gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr) orderOf_dvd_card

private theorem heightImage (k : ℕ) {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f)
    (h : HasFittingHeightLE G k) : HasFittingHeightLE Q k := by
  induction k generalizing G Q with
  | zero =>
    rw [HasFittingHeightLE] at h ⊢
    exact hf.subsingleton
  | succ k ih =>
    rw [HasFittingHeightLE] at h ⊢
    obtain ⟨N,hn,hnil,hh⟩ := h
    have hm : (N.map f).Normal := Subgroup.Normal.map hn _ hf
    refine ⟨N.map f, hm, Group.nilpotent_of_surjective _ (f.subgroupMap_surjective N), ?_⟩
    refine ih (QuotientGroup.map N (N.map f) f (Subgroup.le_comap_map _ _)) ?_ hh
    exact QuotientGroup.map_surjective_of_surjective _ _ _ (QuotientGroup.mk_surjective.comp hf) _

private theorem height (hb : b.Prime) (hc : ¬ b ∣ Fintype.card Δ) (k : ℕ) :
    HasFittingHeightLE (AugSemidirect b Δ) (k+1) ↔ HasFittingHeightLE Δ k := by
  let f := (rightHom : AugSemidirect b Δ →* Δ)
  have hf : Function.Surjective f := rightHom_surjective
  rw [HasFittingHeightLE]
  constructor
  · rintro ⟨N,hn,hN,hk⟩
    have hle : N ≤ f.ker := (fitting hb hc N hn hN).trans range_inl_eq_ker_rightHom.le
    exact heightImage k _ (QuotientGroup.lift_surjective_of_surjective N f hf hle) hk
  · intro hk
    refine ⟨f.ker, inferInstance, ?_, ?_⟩
    · change Group.IsNilpotent (rightHom : AugSemidirect b Δ →* Δ).ker
      rw [← range_inl_eq_ker_rightHom]
      exact Group.nilpotent_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    · let e := QuotientGroup.quotientKerEquivOfSurjective f hf
      exact heightImage k e.symm.toMonoidHom e.symm.surjective hk

private theorem solvable (b : ℕ) (hs : Group.IsSolvable Δ) : Group.IsSolvable (AugSemidirect b Δ) :=
  Group.isSolvable_of_ker_le_range inl rightHom range_inl_eq_ker_rightHom.ge

private theorem unbounded (k : ℕ) : ∃ (D : Type) (_ : Group D) (_ : Fintype D),
    Group.IsSolvable D ∧ ¬ HasFittingHeightLE D k := by
  classical
  induction k with
  | zero =>
    refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, ?_⟩
    rw [HasFittingHeightLE]
    exact not_subsingleton _
  | succ k ih =>
    obtain ⟨D,_,_,hs,hle⟩ := ih
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (Fintype.card D + 1)
    have : NeZero p := ⟨hpr.ne_zero⟩
    have hc := Nat.not_dvd_of_pos_of_lt (Fintype.card_pos (α := D)) hp
    let : Fintype (AugSemidirect p D) :=
      Fintype.ofEquiv (V p D × D) SemidirectProduct.equivProd.symm
    exact ⟨AugSemidirect p D, inferInstance, inferInstance, solvable p hs,
      fun h => hle ((height hpr hc k).mp h)⟩

private theorem intermediate (R : Type*) [Group R] (K : Subgroup (Multiplicative (ZMod 2) × R)) :
    (K.subgroupOf (K ⊔ (MonoidHom.inl (Multiplicative (ZMod 2)) R).range)).index ≤ 2 := by
  let C := Multiplicative (ZMod 2)
  let f := MonoidHom.inl C R
  let J := K ⊔ f.range
  have hr : f.range.Normal := by
    have he : f.range = (MonoidHom.snd C R).ker := by
      ext ⟨x,y⟩
      simp [f, eq_comm]
    rw [he]
    infer_instance
  let rep : C → J := fun x => ⟨f x, Subgroup.mem_sup_right ⟨x,rfl⟩⟩
  let proj : C → J ⧸ K.subgroupOf J := fun x => QuotientGroup.mk (rep x)
  have hsur : Function.Surjective proj := by
    intro y
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨w,hw,t,⟨x,rfl⟩,he⟩ := mem_sup_of_normal_right.mp z.2
    refine ⟨x,QuotientGroup.eq.mpr ?_⟩
    change (f x)⁻¹ * z.1 ∈ K
    rw [← he]
    have hc : Commute (f x) w := by
      apply Prod.ext
      · exact mul_comm _ _
      · change 1 * _ = _ * 1
        simp
    rwa [← hc.eq, inv_mul_cancel_left]
  exact (Nat.card_le_card_of_surjective proj hsur).trans (by
    change Nat.card (Multiplicative (ZMod 2)) ≤ 2
    simp)

end Augmentation
open Augmentation

theorem sec_6_4_unbounded_fitting_height_semidirect_proved :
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
      (K.subgroupOf (K ⊔ (MonoidHom.inl (Multiplicative (ZMod 2)) R).range)).index ≤ 2) := by
  refine ⟨?_, unbounded, intermediate⟩
  intro D _ _ p _ hp _ hc
  refine ⟨faith hp hc, saturation hp hc _ ?_, core hp hc, closureTop hp hc,
    noSubnormal _ (closureTop hp hc), fitting hp hc, height hp hc, solvable p⟩
  exact fun _ _ => Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end AbSurfStrongTate
