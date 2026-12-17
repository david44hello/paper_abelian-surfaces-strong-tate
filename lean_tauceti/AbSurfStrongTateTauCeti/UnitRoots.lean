-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Unit roots of the trace polynomial and its quadratic twist. -/

public section
namespace AbSurfStrongTateTauCeti
open Polynomial

variable {q : ℕ} [Fact q.Prime]

private theorem smallIff (x : ℤ_[q]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

private theorem unitIff (x : ℤ_[q]) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [Ne, ← smallIff, ← PadicInt.not_isUnit_iff, not_not]

/-- The two roots of the trace polynomial are defined over the q-adic integers
and are distinguished by reduction. The root reducing to the trace is a unit. -/
theorem splitTrace (a : ℤ_[q]) (ha : PadicInt.toZMod a ≠ 0) :
    ∃ α β : ℤ_[q], α + β = a ∧ α * β = q ∧ IsUnit α ∧ ¬ IsUnit β ∧
      PadicInt.toZMod α = PadicInt.toZMod a ∧ PadicInt.toZMod β = 0 := by
  let f : Polynomial ℤ_[q] := X^2 - C a * X + C (q : ℤ_[q])
  have hd : f.derivative.aeval a = a := by simp [f]; ring
  have hu : ‖f.derivative.aeval a‖ = 1 := by
    rw [hd]; exact PadicInt.isUnit_iff.mp ((unitIff a).mpr ha)
  have h : ‖f.aeval a‖ < ‖f.derivative.aeval a‖ ^ 2 := by
    rw [hu,one_pow,smallIff]
    simp [f,sq]
  obtain ⟨α,hα,hclose,_,_⟩ := hensels_lemma h
  rw [hu,smallIff,map_sub,sub_eq_zero] at hclose
  have hβ : PadicInt.toZMod (a - α) = 0 := by rw [map_sub,hclose,sub_self]
  refine ⟨α, a-α, by ring, ?_, (unitIff _).mpr (hclose ▸ ha), ?_, hclose, hβ⟩
  · simp [f] at hα
    linear_combination -hα
  · rw [unitIff,hβ]
    simp

/-- For the product and its twist the unit roots are opposite and distinct
even after reduction. Their unordered pair exhausts the square roots of
the unit eigenvalue after the unramified quadratic change. -/
theorem oppositeUnitRoots (p q : ℕ) [Fact q.Prime] (hp : 0 < p) (hpq : p < q) (hq : 2 < q) :
    ∃ α β : ℤ_[q], α + β = p ∧ α * β = q ∧ IsUnit α ∧ ¬ IsUnit β ∧
      PadicInt.toZMod α = p ∧ PadicInt.toZMod (-α) = -(p : ZMod q) ∧
      PadicInt.toZMod α ≠ PadicInt.toZMod (-α) ∧
      (∀ z : ℤ_[q], (z^2 - (p : ℤ_[q])*z + q = 0 ∧ IsUnit z) ↔ z = α) ∧
      (∀ z : ℤ_[q], (z^2 + (p : ℤ_[q])*z + q = 0 ∧ IsUnit z) ↔ z = -α) ∧
      (∀ z : ℤ_[q], z^2 = α^2 ↔ z = α ∨ z = -α) ∧
      (∀ z : ZMod q, z^2 = (p : ZMod q)^2 ↔ z = p ∨ z = -(p : ZMod q)) := by
  have hn : (p : ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp (Nat.not_dvd_of_pos_of_lt hp hpq)
  have h2 : (2 : ZMod q) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq))
  obtain ⟨α,β,hs,hm,hu,hv,hr,_⟩ := splitTrace (q := q) (p : ℤ_[q]) (by rwa [map_natCast])
  rw [map_natCast] at hr
  refine ⟨α,β,hs,hm,hu,hv,hr,by rw [map_neg,hr],?_,?_,?_,fun _ => sq_eq_sq_iff_eq_or_eq_neg,
    fun _ => sq_eq_sq_iff_eq_or_eq_neg⟩
  · rw [map_neg,hr]
    intro he
    exact mul_ne_zero h2 hn (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he)
  · intro z
    rw [← hs,← hm, show z^2 - (α+β)*z + α*β = (z-α)*(z-β) by ring,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact ⟨fun ⟨h,hz⟩ => h.resolve_right (fun he => hv (he ▸ hz)),
      fun he => ⟨Or.inl he,he.symm ▸ hu⟩⟩
  · intro z
    rw [← hs,← hm, show z^2 + (α+β)*z + α*β = (z+α)*(z+β) by ring,
      mul_eq_zero, ← eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero]
    exact ⟨fun ⟨h,hz⟩ => h.resolve_right (fun he => hv (by simpa [he] using hz.neg)),
      fun he => ⟨Or.inl he,he.symm ▸ hu.neg⟩⟩

end AbSurfStrongTateTauCeti
