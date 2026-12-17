-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two opposite traces at the inert auxiliary prime, by an exact count
of the fibres over the x-coordinate of an arbitrary Weierstrass model. -/

public section
namespace AbSurfStrongTateTauCeti

open WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F]

private def radicand (E : WeierstrassCurve F) (x : F) : F :=
  4 * x^3 + E.b₂ * x^2 + 2 * E.b₄ * x + E.b₆

open scoped Classical in
private theorem fibre (E : WeierstrassCurve F) (hF : ringChar F ≠ 2) (x : F) :
    (Nat.card {y : F // E.toAffine.Equation x y} : ℤ) =
      quadraticChar F (radicand E x) + 1 := by
  classical
  have h2 := Ring.two_ne_zero hF
  let e : F ≃ F := (Equiv.mulLeft₀ 2 h2).trans (Equiv.addRight (E.a₁ * x + E.a₃))
  have he (y : F) : E.toAffine.Equation x y ↔ (e y)^2 = radicand E x := by
    change E.toAffine.Equation x y ↔ (2*y + (E.a₁*x + E.a₃))^2 = radicand E x
    rw [Affine.equation_iff]
    unfold radicand b₂ b₄ b₆
    constructor
    · intro h; linear_combination 4*h
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 2 h2)
      linear_combination h
  let f : {y : F // E.toAffine.Equation x y} ≃ {z : F // z^2 = radicand E x} :=
    e.subtypeEquiv he
  rw [Nat.card_congr f]
  simpa only [Set.toFinset_card, ← Nat.card_eq_fintype_card] using! quadraticChar_card_sqrts hF (radicand E x)

open scoped Classical in
private theorem traceByFibres (E : WeierstrassCurve F) (hF : ringChar F ≠ 2) :
    E.frobeniusTrace = - ∑ x : F, quadraticChar F (radicand E x) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype E.toAffine.Equation), Nat.card_sigma]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, fibre E hF,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card (α := F)]
  ring

/-- Twisting by parameters whose discriminant is a nonsquare negates the trace. -/
theorem nonsquareTwistTrace (E : WeierstrassCurve F) (hF : ringChar F ≠ 2)
    (t n : F) (h : ¬IsSquare (t^2 - 4*n)) :
    (E.quadraticTwistOf t n).frobeniusTrace = -E.frobeniusTrace := by
  classical
  let D := t^2 - 4*n
  have hD : D ≠ 0 := fun he => h (show IsSquare D from he.symm ▸ IsSquare.zero)
  have hχ : quadraticChar F D = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h
  have hdisc (x : F) :
      radicand (E.quadraticTwistOf t n) (D*x) = D^3 * radicand E x := by
    simp only [radicand, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf, D]
    ring
  rw [traceByFibres _ hF, traceByFibres _ hF, neg_inj, ← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ D hD)
  intro x
  change - quadraticChar F (radicand E x) =
    quadraticChar F (radicand (E.quadraticTwistOf t n) (D*x))
  rw [hdisc, map_mul, map_pow, hχ]
  ring

/-- The ordinary model with trace a and its nonsquare twist have traces a
and −a. Both are ordinary, including in small odd characteristic. -/
theorem ordinaryTwistPair (p : ℕ) [ExpChar F p] (E : WeierstrassCurve F) [E.IsElliptic]
    (hF : ringChar F ≠ 2) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) (ht : E.frobeniusTrace = a) :
    E.IsOrdinary p ∧ ∃ t n : F, ¬ IsSquare (t^2 - 4*n) ∧
      (E.quadraticTwistOf t n).IsElliptic ∧ (E.quadraticTwistOf t n).IsOrdinary p ∧
      (E.quadraticTwistOf t n).frobeniusTrace = -a := by
  have h2 := Ring.two_ne_zero hF
  obtain ⟨D,hD⟩ := FiniteField.exists_nonsquare hF
  let n := -D / 4
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2^2 by ring]
    exact pow_ne_zero _ h2
  have hd : (0 : F)^2 - 4*n = D := by simp [n,mul_div_cancel₀ _ h4]
  have hn : ¬ IsSquare ((0 : F)^2 - 4*n) := hd.symm ▸ hD
  have hi : (E.quadraticTwistOf 0 n).IsElliptic := by
    rw [isElliptic_quadraticTwistOf_iff,hd,isUnit_iff_ne_zero]
    exact ⟨fun he => hD (he.symm ▸ IsSquare.zero),inferInstance⟩
  have he := (nonsquareTwistTrace E hF 0 n hn).trans (congrArg Neg.neg ht)
  refine ⟨?_, 0, n, hn, hi, ?_, he⟩
  · rwa [isOrdinary_iff_not_dvd_frobeniusTrace,ht]
  · rwa [isOrdinary_iff_not_dvd_frobeniusTrace,he,dvd_neg]

end AbSurfStrongTateTauCeti
