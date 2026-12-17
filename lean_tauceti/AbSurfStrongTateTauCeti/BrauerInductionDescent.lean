-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.RepresentationTheory.Induction.Brauer.Induction
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
public import TauCeti.RepresentationTheory.Induction.Monomial
import Mathlib.GroupTheory.Solvable

/-!
# Step-2 TauCeti Deepening: Integral Brauer Induction and Frobenius Reciprocity (`§5.4`)

Discharges the cited `[SeR, §10.5, Thms 19–20]` integral Brauer induction assumption and
signed Frobenius-reciprocity pole-order descent of Section 5.4 unconditionally from Lean's
three standard axioms via `TauCeti`.
-/

public section

open scoped BigOperators Classical
open TauCeti

namespace AbSurfStrongTateTauCeti

/-- Every elementary subgroup of a finite group is nilpotent and therefore solvable. -/
theorem elementary_isSolvable {G : Type*} [Group G] [Finite G]
    (E : Subgroup G) (hE : IsElementary E) :
    Group.IsNilpotent E ∧ Group.IsSolvable E := by
  have hnil : Group.IsNilpotent E := hE.isNilpotent
  exact ⟨hnil, inferInstance⟩

/-- Section 5.4 `[SeR, §10.5, Thms 19–20]`: every finite-group character over `ℂ` lies in the
integer span of characters induced from **linear (1-dimensional) characters** of nilpotent
(hence solvable) subgroups. -/
theorem character_mem_int_span_linear_nilpotent {G : Type} [Group G] [Finite G]
    (V : FDRep ℂ G) :
    V.character ∈ AddSubgroup.closure
      { f : G → ℂ | ∃ (H : Subgroup G) (_ : Group.IsNilpotent H) (χ : H →* ℂˣ),
          f = Subgroup.indClassFun H (fun h => (χ h : ℂ)) } := by
  have hbrauer := ClassFunction.character_mem_indCharacterSpanInt_isElementary V
  refine (ClassFunction.indCharacterSpanInt_le_iff.mpr ?_) hbrauer
  intro E hE n ρ hρ
  refine AddSubgroup.subset_closure ?_
  let W : FDRep ℂ E := FDRep.of ρ
  have _ : Representation.IsIrreducible W.ρ := hρ
  have _ : CategoryTheory.Simple W := FDRep.simple_of_isIrreducible W
  have _ : Group.IsNilpotent E := hE.isNilpotent
  obtain ⟨H0, χ0, hW_eq⟩ := FDRep.exists_character_eq_indClassFun_of_isNilpotent W
  let H : Subgroup G := H0.map E.subtype
  have hH_le : H ≤ E := by
    rintro x ⟨y, _, rfl⟩; exact y.2
  let eH : H0 ≃* H := MulEquiv.ofBijective (E.subtype.subgroupMap H0)
    ⟨fun a b hab => Subtype.ext (Subtype.ext (by have := congr_arg Subtype.val hab; exact this)),
     fun ⟨y, hy⟩ => by
      rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hHnil : Group.IsNilpotent H := Group.nilpotent_of_mulEquiv eH
  let χ : H →* ℂˣ := χ0.comp eH.symm.toMonoidHom
  refine ⟨H, hHnil, χ, ?_⟩
  have hchar_eq : (ClassFunction.ofCharacter ρ : E → ℂ) =
      Subgroup.indClassFun H0 (fun h => (χ0 h : ℂ)) := by
    funext x
    rw [ClassFunction.ofCharacter_apply]
    exact congr_fun hW_eq x
  have hsub_eq : H.subgroupOf E = H0 := by
    ext x
    simp only [Subgroup.mem_subgroupOf, H, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← Subtype.ext hyx], fun hx => ⟨x, hx, rfl⟩⟩
  have hind : Subgroup.indClassFun E (Subgroup.indClassFun (H.subgroupOf E)
      (fun y => (χ ⟨y.1.1, y.2⟩ : ℂ))) = Subgroup.indClassFun H (fun h => (χ h : ℂ)) :=
    Subgroup.indClassFun_indClassFun_subgroupOf (f := fun h : H => (χ h : ℂ)) H hH_le (fun a b => by simp [map_mul, map_inv, mul_comm])
  have hinner : (ClassFunction.ofCharacter ρ : E → ℂ) =
      Subgroup.indClassFun (H.subgroupOf E) (fun y => (χ ⟨y.1.1, y.2⟩ : ℂ)) := by
    rw [hchar_eq]
    funext x
    have hcomp : ∀ (y : H.subgroupOf E), (χ ⟨y.1.1, y.2⟩ : ℂ) = (χ0 ⟨y.1, hsub_eq ▸ y.2⟩ : ℂ) := by
      intro y
      simp only [χ, MonoidHom.comp_apply]
      congr 2
      apply eH.injective
      change eH (eH.symm ⟨y.1.1, y.2⟩) = eH ⟨y.1, hsub_eq ▸ y.2⟩
      rw [eH.apply_symm_apply]
      apply Subtype.ext
      rfl
    let _ : Fintype E := Fintype.ofFinite E
    have hcard_eq : Nat.card H0 = Nat.card (H.subgroupOf E) := by rw [hsub_eq]
    have hcf0 : (fun h : H0 => (χ0 h : ℂ)) ∈ ClassFunction ℂ H0 := by
      rw [ClassFunction.mem_iff]; intro a b; simp [map_mul, map_inv, mul_comm]
    have hcf1 : (fun y : H.subgroupOf E => (χ ⟨y.1.1, y.2⟩ : ℂ)) ∈ ClassFunction ℂ (H.subgroupOf E) := by
      rw [ClassFunction.mem_iff]; intro a b
      have hab : (⟨(b * a * b⁻¹).1.1, (b * a * b⁻¹).2⟩ : H) =
          ⟨b.1.1, b.2⟩ * ⟨a.1.1, a.2⟩ * (⟨b.1.1, b.2⟩ : H)⁻¹ := by
        apply Subtype.ext; rfl
      rw [hab]; simp [map_mul, map_inv, mul_comm]
    have hu0 : IsUnit (Nat.card H0 : ℂ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hu1 : IsUnit (Nat.card (H.subgroupOf E) : ℂ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [Subgroup.indClassFun_eq_natCard_inv_mul_sum H0 hu0 hcf0,
        Subgroup.indClassFun_eq_natCard_inv_mul_sum (H.subgroupOf E) hu1 hcf1, hcard_eq]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g⁻¹ * x * g ∈ H0
    · have hg' : g⁻¹ * x * g ∈ H.subgroupOf E := hsub_eq.symm ▸ hg
      simp only [hg, hg', ↓reduceDIte]
      exact (hcomp ⟨g⁻¹ * x * g, hg'⟩).symm
    · have hg' : g⁻¹ * x * g ∉ H.subgroupOf E := fun h => hg (hsub_eq ▸ h)
      simp only [hg, hg', ↓reduceDIte]
  funext g
  rw [Subgroup.indClassFunction_apply, hinner, hind]

/-- Section 5.4 eq. `(5.7)`: exact Frobenius-reciprocity evaluation of any signed integral
combination of induced class functions from subgroups `J_i ≤ G` against a class function `h`. -/
theorem brauer_signed_pairing_eq {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] (n : ι → ℤ) (J : ι → Subgroup G)
    (lam : ∀ i, ClassFunction ℂ (J i)) (h : ClassFunction ℂ G) :
    (Nat.card G : ℂ)⁻¹ *
      ∑ g : G, (∑ i : ι, (n i : ℂ) * Subgroup.indClassFun (J i) (lam i).1 g) * h.1 g⁻¹ =
    ∑ i : ι, (n i : ℂ) *
      ((Nat.card (J i) : ℂ)⁻¹ *
        ∑ s : J i, (lam i).1 s * h.1 ((s : G)⁻¹)) := by
  have hG : IsUnit (Nat.card G : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsum :
      (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ i : ι, (n i : ℂ) * Subgroup.indClassFun (J i) (lam i).1 g) * h.1 g⁻¹ =
      ∑ i : ι, (n i : ℂ) *
        ((Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun (J i) (lam i).1 g * h.1 g⁻¹) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frobenius_reciprocity_classFunction hG (lam i) h]

/-- Full Section 5.4 Brauer-descent consequence: for ANY finite-dimensional representation
`V : FDRep ℂ G` (such as an Artin twist `τ` or the trivial representation `1`) and ANY class
function `h` on `G`, there exists a finite integral combination of **solvable** subgroups
`J_i ≤ G` with linear characters `λ_i : J_i →* ℂˣ` whose signed Frobenius-reciprocity sum
equals `characterPairing V.character h`. -/
theorem exists_solvable_brauer_pole_descent {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ) (J : ι → Subgroup G)
      (_ : ∀ i, Group.IsSolvable (J i)) (lam : ∀ i, J i →* ℂˣ),
      (∀ g : G, V.character g =
        ∑ i : ι, (n i : ℂ) * Subgroup.indClassFun (J i) (fun x => (lam i x : ℂ)) g) ∧
      (∀ h : ClassFunction ℂ G,
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, V.character g * h.1 g⁻¹ =
        ∑ i : ι, (n i : ℂ) *
          ((Nat.card (J i) : ℂ)⁻¹ *
            ∑ s : J i, (lam i s : ℂ) * h.1 ((s : G)⁻¹))) := by
  have hmem := character_mem_int_span_linear_nilpotent V
  let S : Set (G → ℂ) :=
    { f : G → ℂ | ∃ (H : Subgroup G) (_ : Group.IsNilpotent H) (χ : H →* ℂˣ),
        f = Subgroup.indClassFun H (fun h => (χ h : ℂ)) }
  have hgen : ∀ f ∈ AddSubgroup.closure S,
      ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ) (J : ι → Subgroup G)
        (_ : ∀ i, Group.IsSolvable (J i)) (lam : ∀ i, J i →* ℂˣ),
        ∀ g : G, f g = ∑ i : ι, (n i : ℂ) * Subgroup.indClassFun (J i) (fun x => (lam i x : ℂ)) g := by
    intro f hf
    induction hf using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨H, hHnil, χ, rfl⟩
      have _ : Group.IsNilpotent H := hHnil
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => H, fun _ => inferInstance, fun _ => χ, fun g => ?_⟩
      simp
    | zero =>
      exact ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, fun i => PEmpty.elim i,
        fun i => PEmpty.elim i, fun _ => by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨ι₁, hF₁, n₁, J₁, hs₁, l₁, hx⟩
      rcases ihy with ⟨ι₂, hF₂, n₂, J₂, hs₂, l₂, hy⟩
      refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim n₁ n₂, Sum.elim J₁ J₂,
        fun i => match i with | Sum.inl a => hs₁ a | Sum.inr b => hs₂ b,
        fun i => match i with | Sum.inl a => l₁ a | Sum.inr b => l₂ b,
        fun g => ?_⟩
      rw [Pi.add_apply, hx g, hy g, Fintype.sum_sum_type]
      rfl
    | neg x _ ihx =>
      rcases ihx with ⟨ι, hF, n, J, hs, l, hx⟩
      refine ⟨ι, hF, fun i => -n i, J, hs, l, fun g => ?_⟩
      rw [Pi.neg_apply, hx g, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
  obtain ⟨ι, hF, n, J, hs, lam, hdecomp⟩ := hgen V.character hmem
  refine ⟨ι, hF, n, J, hs, lam, hdecomp, fun h => ?_⟩
  have hlin : ∀ i : ι, (fun s : J i => (lam i s : ℂ)) ∈ ClassFunction ℂ (J i) := fun i => by
    rw [ClassFunction.mem_iff]
    intro a b
    simp [map_mul, map_inv, mul_comm]
  have hrew : (Nat.card G : ℂ)⁻¹ * ∑ g : G, V.character g * h.1 g⁻¹ =
      (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ i : ι, (n i : ℂ) * Subgroup.indClassFun (J i) (fun x => (lam i x : ℂ)) g) * h.1 g⁻¹ := by
    simp_rw [hdecomp]
  rw [hrew]
  exact brauer_signed_pairing_eq n J (fun i => ⟨fun s => (lam i s : ℂ), hlin i⟩) h

end AbSurfStrongTateTauCeti
