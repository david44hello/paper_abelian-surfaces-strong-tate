-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Nodup

/-! Local elliptic models for the two-prime construction. -/

@[expose] public section
namespace AbSurfStrongTateTauCeti
open WeierstrassCurve TauCeti.Isogeny

/-- An integral model of the Legendre family. -/
def legendreCurve {R : Type*} [CommRing R] (t : R) : WeierstrassCurve R :=
  ⟨0,-(t+1),0,t,0⟩

theorem legendreEquation {R : Type*} [CommRing R] (t x y : R) :
    (legendreCurve t).toAffine.Equation x y ↔ y^2 = x * (x-1) * (x-t) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [legendreCurve]
  ring_nf

theorem legendreInvariants {R : Type*} [CommRing R] (t : R) :
    (legendreCurve t).Δ = 16*t^2*(t-1)^2 ∧
    (legendreCurve t).c₄ = 16*(t^2 - t + 1) := by
  simp [legendreCurve, Δ, c₄, b₂, b₄, b₆, b₈]
  constructor <;> ring

theorem rationalModel :
    (legendreCurve (-44 : ℚ)).IsElliptic ∧
    padicValInt 11 (-44) = 1 ∧ (-44 : ZMod 43) = -1 ∧
    padicValInt 11 (legendreCurve (-44 : ℤ)).Δ = 2 ∧
    ¬ (11 : ℤ) ∣ (legendreCurve (-44 : ℤ)).c₄ := by
  rw [WeierstrassCurve.isElliptic_iff, (legendreInvariants _).1,
    (legendreInvariants _).1, (legendreInvariants _).2]
  refine ⟨by norm_num, ?_⟩
  decide +kernel

private theorem vanishes11 : (16 : ZMod 11) * (-44)^2 * (-44-1)^2 = 0 := by decide +kernel

private theorem unit11 : (16 : ZMod 11) * ((-44)^2 - (-44) + 1) ≠ 0 := by decide +kernel

/-- The model at eleven is minimal and has multiplicative reduction. -/
theorem multiplicativeEleven [Fact (Nat.Prime 11)] :
    ((legendreCurve (-44 : ℤ_[11])).baseChange ℚ_[11]).HasMultiplicativeReduction ℤ_[11] := by
  let W := legendreCurve (-44 : ℤ_[11])
  have hδ : W.Δ ∈ IsLocalRing.maximalIdeal ℤ_[11] := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← (PadicInt.residueField (p := 11)).injective.eq_iff]
    simp only [W, (legendreInvariants _).1, map_mul, map_pow, map_sub, map_neg, map_one, map_zero,
      map_ofNat]
    exact vanishes11
  have h4 : W.c₄ ∉ IsLocalRing.maximalIdeal ℤ_[11] := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← (PadicInt.residueField (p := 11)).injective.eq_iff]
    simp only [W, (legendreInvariants _).2, map_mul, map_pow, map_sub, map_add, map_neg, map_one,
      map_zero, map_ofNat]
    exact unit11
  have hm : IsMinimal ℤ_[11] (W.baseChange ℚ_[11]) :=
    isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ _ W
      (.inr (IsLocalRing.notMem_maximalIdeal.mp h4))
  refine ⟨?_, ?_⟩
  · rw [baseChange,map_Δ, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hδ
  · rw [baseChange,map_c₄, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact h4

/-- The trace forces ordinary reduction and gives an equality of actual Frobenius
endomorphisms, in addition to the two distinct residual unit roots. -/
theorem traceModel (p q : ℕ) [Fact q.Prime] (hp : 0 < p) (hpq : p < q) (hq : 2 < q)
    (E : WeierstrassCurve (ZMod q)) [E.IsElliptic] (ht : E.frobeniusTrace = p) :
    E.IsOrdinary q ∧ (p : ℤ)^2 ≤ 4*q ∧
    (let π := Hom.ofIsogeny (frobeniusIsogeny E.toAffine)
     π.comp π = (p : ℤ) • π - q • Hom.id E.toAffine) ∧
    ((p : ZMod q) ≠ 0 ∧ (p : ZMod q) ≠ -(p : ZMod q)) := by
  have hn : (p : ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp (Nat.not_dvd_of_pos_of_lt hp hpq)
  have hcard : Nat.card (ZMod q) = q := by rw [Nat.card_eq_fintype_card,ZMod.card]
  refine ⟨?_, ?_, ?_, hn, ?_⟩
  · rw [isOrdinary_iff_not_dvd_frobeniusTrace, ht]
    exact_mod_cast Nat.not_dvd_of_pos_of_lt hp hpq
  · have h := E.frobeniusTrace_sq_le_four_mul_card
    rwa [ht,hcard] at h
  · have he := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny E.toAffine
    change E.toAffine.frobeniusTrace = _ at ht
    rwa [ht,hcard] at he
  · have h2 : (2 : ZMod q) ≠ 0 := by
      simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq))
    intro he
    exact mul_ne_zero h2 hn (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact he)


private theorem traceOfCount {q : ℕ} [Fact q.Prime] (W : WeierstrassCurve (ZMod q))
    (P : ZMod q × ZMod q → Prop) [DecidablePred P]
    (hP : ∀ x y, W.toAffine.Equation x y ↔ P (x,y)) :
    W.frobeniusTrace = (q : ℤ) - (Finset.univ.filter P).card := by
  have he : (fun z : ZMod q × ZMod q => W.toAffine.Equation z.1 z.2) = P :=
    funext fun z => propext (hP z.1 z.2)
  rw [frobeniusTrace_def, pointCount_def, he, Nat.card_eq_fintype_card,
    ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]

private def condition43 (z : ZMod 43 × ZMod 43) : Prop :=
  z.2 ^ 2 = z.1 * (z.1 - 1) * (z.1 + 1)

private instance : DecidablePred condition43 := fun z => by unfold condition43; infer_instance

set_option maxHeartbeats 2000000 in
private theorem count43 : (Finset.univ.filter condition43).card = 43 := by
  decide +kernel

private theorem smooth43 : (16 : ZMod 43) * (-1)^2 * (-1-1)^2 ≠ 0 := by decide +kernel

/-- The reduction at 43 has 43 affine points, hence trace zero. In particular
its Frobenius polynomial has no root in the field of seven elements. -/
theorem reduction43 [Fact (Nat.Prime 43)] :
    (legendreCurve (-44 : ZMod 43)).IsElliptic ∧
    (legendreCurve (-44 : ZMod 43)).frobeniusTrace = 0 ∧
    ∀ x : ZMod 7, x^2 + 43 ≠ 0 := by
  rw [show (-44 : ZMod 43) = -1 from rationalModel.2.2.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [isElliptic_iff, isUnit_iff_ne_zero, (legendreInvariants _).1]
    exact smooth43
  · rw [traceOfCount _ condition43 (by
      intro x y
      simp [legendreEquation,condition43]), count43]
    norm_num
  · decide +kernel

/-- An explicit witness for the admissible pair p = 11, q = 131. -/
def witness131 : WeierstrassCurve (ZMod 131) := ⟨0,0,0,1,39⟩

private def condition131 (z : ZMod 131 × ZMod 131) : Prop :=
  z.2 ^ 2 = z.1 ^ 3 + z.1 + 39

private instance : DecidablePred condition131 := fun z => by unfold condition131; infer_instance

set_option maxHeartbeats 4000000 in
private theorem count131 : (Finset.univ.filter condition131).card = 120 := by
  decide +kernel

private theorem smooth131 : witness131.Δ ≠ 0 := by decide +kernel

theorem traceEleven [Fact (Nat.Prime 131)] :
    witness131.IsElliptic ∧ witness131.frobeniusTrace = 11 ∧ witness131.IsOrdinary 131 := by
  have he : witness131.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    exact smooth131
  have ht : witness131.frobeniusTrace = 11 := by
    rw [traceOfCount _ condition131 (by
      intro x y
      simp [WeierstrassCurve.Affine.equation_iff,witness131,condition131]), count131]
    norm_num
  exact ⟨he,ht,(traceModel 11 131 (by decide) (by decide) (by decide) _
    (by simpa using ht)).1⟩

end AbSurfStrongTateTauCeti
