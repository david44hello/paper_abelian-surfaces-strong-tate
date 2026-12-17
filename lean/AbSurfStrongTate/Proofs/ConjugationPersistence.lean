-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Symplectic elimination using symmetric shears. -/

public section
namespace AbSurfStrongTate

open scoped commutatorElement
variable {G : Type*} [Group G]

/-- No normality is needed of the subgroup corresponding to the real extension. -/
theorem products_le (c : G) (W : Subgroup G) (hW : ∀ g : G, g * c * g⁻¹ ∈ W) :
    conjProducts c ≤ W := by
  have hcore : c ∈ W.normalCore := hW
  refine le_trans (Subgroup.normalClosure_le_normal ?_) W.normalCore_le
  rintro _ ⟨g, h, rfl⟩
  exact W.normalCore.mul_mem (Subgroup.Normal.conj_mem inferInstance c hcore g)
    (Subgroup.Normal.conj_mem inferInstance c hcore h)

private theorem pair_mem (c : G) (hc : c * c = 1) (x : G) :
    x * (c * x⁻¹ * c⁻¹) ∈ conjProducts c := by
  refine Subgroup.subset_normalClosure ⟨x, 1, ?_⟩
  have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  simp [hi, mul_assoc]

/-- For two commuting factors exchanged by conjugation, the products contain both
factors as soon as the first factor is perfect. -/
theorem exchange (c : G) (hc : c * c = 1) (P Q : Subgroup G)
    [Group.IsPerfect P] (hex : ∀ x : G, x ∈ P ↔ c * x * c⁻¹ ∈ Q)
    (hcomm : ∀ x ∈ P, ∀ y ∈ Q, Commute x y) :
    P ⊔ Q ≤ conjProducts c := by
  have : (conjProducts c).Normal := by unfold conjProducts; infer_instance
  have hP : P ≤ conjProducts c := by
    rw [← P.commutator_eq_self, Subgroup.commutator_le]
    intro x hx y hy
    have hm := Subgroup.commutator_le_right P (conjProducts c)
      (Subgroup.commutator_mem_commutator hx (pair_mem c hc y))
    have hQ := (hex y⁻¹).mp (P.inv_mem hy)
    rw [commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_commute.mpr (hcomm x hx _ hQ),
      mul_one, mul_inv_cancel_right] at hm
    exact hm
  refine sup_le hP ?_
  intro y hy
  have hm := hP ((hex (c⁻¹ * y * c)).mpr (by simpa [mul_assoc] using hy))
  have hcj := Subgroup.Normal.conj_mem (show (conjProducts c).Normal from inferInstance)
    (c⁻¹ * y * c) hm c
  simpa [mul_assoc] using hcj

/-- It suffices to generate normally by elements having square roots inverted by c.
For an additive root group in odd characteristic use half the parameter. -/
theorem rootGroups (c : G) (hc : c * c = 1) (P : Subgroup G)
    (roots : Set G) (hgen : P ≤ Subgroup.normalClosure roots)
    (hsq : ∀ x ∈ roots, ∃ y : G, y * y = x ∧ c * y * c⁻¹ = y⁻¹) :
    P ≤ conjProducts c := by
  have : (conjProducts c).Normal := by unfold conjProducts; infer_instance
  refine hgen.trans (Subgroup.normalClosure_le_normal ?_)
  intro x hx
  obtain ⟨y, rfl, hinv⟩ := hsq x hx
  have h : c * y⁻¹ * c⁻¹ = y := by
    simpa [mul_assoc] using congrArg Inv.inv hinv
  change y * y ∈ conjProducts c
  simpa only [h] using pair_mem c hc y

/-- An abelian quotient of the restricted image still kills each perfect subgroup. -/
theorem abelianStep (P W H : Subgroup G) [Group.IsPerfect P]
    (hP : P ≤ W) (hab : ⁅W, W⁆ ≤ H) : P ≤ H := by
  exact P.commutator_eq_self.ge.trans ((Subgroup.commutator_mono hP hP).trans hab)


private theorem pairOfConj {G : Type*} [Group G] (c : G) (hc : c * c = 1) (y x : G)
    (h : y * c = x * c * y) : x ∈ conjProducts c := by
  apply Subgroup.subset_normalClosure
  refine ⟨y, 1, ?_⟩
  rw [h, mul_inv_cancel_right, one_mul, inv_one, mul_one, mul_assoc, hc, mul_one]

namespace SympReduction
open Matrix

variable {K : Type*} [Field K]
private abbrev Block (K : Type*) := Matrix (Fin 2) (Fin 2) K
private abbrev Full (K : Type*) := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K

/-- A left shear makes the leading block invertible. If every tested shear
failed, all six maximal minors of the first two columns would vanish. -/
private theorem pivot (h2 : (2 : K) ≠ 0) (A C P Q : Block K)
    (hs : Aᵀ * C = Cᵀ * A) (hi : P * A + Q * C = 1) :
    ∃ S : Block K, Sᵀ = S ∧ IsUnit (A + S * C).det := by
  by_contra! h
  have vanish (S : Block K) (hS : Sᵀ = S) : (A + S * C).det = 0 :=
    by simpa [isUnit_iff_ne_zero] using h S hS
  have h0 := vanish 0 (by simp)
  have h1 := vanish 1 (by simp)
  have h3 := vanish !![1,0;0,0] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have h4 := vanish !![0,0;0,1] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have h5 := vanish !![0,1;1,0] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have h6 := congrArg (fun M : Block K => M 0 1) hs
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    at h0 h1 h3 h4 h5 h6
  have h32 : C 0 0 * A 1 1 - C 0 1 * A 1 0 = 0 := by linear_combination h3 - h0
  have h14 : A 0 0 * C 1 1 - A 0 1 * C 1 0 = 0 := by linear_combination h4 - h0
  have h34 : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 0 := by
    linear_combination h1 - h0 - h32 - h14
  have h13 : A 0 0 * C 0 1 - A 0 1 * C 0 0 = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination h5 - h0 + h34 + h6
  have h24 : A 1 0 * C 1 1 - A 1 1 * C 1 0 = 0 := by linear_combination h6 - h13
  have hdet : (P * A + Q * C).det = 0 := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination
      (P 0 0 * P 1 1 - P 0 1 * P 1 0) * h0 +
      (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * h34 +
      (P 0 0 * Q 1 0 - Q 0 0 * P 1 0) * h13 +
      (P 0 0 * Q 1 1 - Q 0 1 * P 1 0) * h14 +
      (Q 0 0 * P 1 1 - P 0 1 * Q 1 0) * h32 +
      (P 0 1 * Q 1 1 - Q 0 1 * P 1 1) * h24
  rw [hi, det_one] at hdet
  exact one_ne_zero hdet

private theorem symmetrize (A : Block K) :
    ∃ S : Block K, Sᵀ = S ∧ IsUnit S.det ∧ (A * S)ᵀ = A * S := by
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · refine ⟨1, by simp, by simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb,hc]
    · refine ⟨!![(A 0 0 - A 1 1) / A 1 0, 1; 1, 0], ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> rfl
      · simp [Matrix.det_fin_two]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hc]
  · refine ⟨!![0, 1; 1, (A 1 1 - A 0 0) / A 0 1], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hb]

private theorem spData (A B C D : Block K)
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin 2) K) :
    Aᵀ * C = Cᵀ * A ∧ A * Bᵀ = B * Aᵀ ∧
      Aᵀ * D = 1 + Cᵀ * B ∧ Dᵀ * A + (-Bᵀ) * C = 1 := by
  have ht := SymplecticGroup.transpose_mem h
  simp only [SymplecticGroup.mem_iff, Matrix.J, transpose_transpose, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_inj, mul_zero, mul_one, mul_neg, zero_add,
    add_zero] at h ht
  have hd := ht.2.2.1
  simp only [neg_mul, ← sub_eq_add_neg] at h ht
  have he : Aᵀ * D - Cᵀ * B = 1 := by rw [← neg_sub, ht.2.1, neg_neg]
  exact ⟨(sub_eq_zero.mp ht.1).symm, (sub_eq_zero.mp h.1).symm,
    sub_eq_iff_eq_add.mp he, hd⟩

private theorem symmDiag (W : Submonoid (Full K))
    (hu : ∀ S : Block K, Sᵀ = S → fromBlocks 1 S 0 1 ∈ W)
    (hl : ∀ S : Block K, Sᵀ = S → fromBlocks 1 0 S 1 ∈ W)
    (S : Block K) (hs : Sᵀ = S) (hi : IsUnit S.det) :
    fromBlocks S 0 0 S⁻¹ ∈ W := by
  have hh : (-S⁻¹)ᵀ = -S⁻¹ := by rw [transpose_neg, transpose_nonsing_inv, hs]
  have h := W.mul_mem (W.mul_mem (W.mul_mem (hu S hs) (hl _ hh)) (hu S hs))
    (W.mul_mem (W.mul_mem (hu (-1) (by simp)) (hl 1 (by simp))) (hu (-1) (by simp)))
  simpa [fromBlocks_multiply, S.mul_nonsing_inv hi, S.nonsing_inv_mul hi] using h

private theorem allDiag (W : Submonoid (Full K))
    (hu : ∀ S : Block K, Sᵀ = S → fromBlocks 1 S 0 1 ∈ W)
    (hl : ∀ S : Block K, Sᵀ = S → fromBlocks 1 0 S 1 ∈ W)
    (A : Block K) (ha : IsUnit A.det) :
    fromBlocks A 0 0 Aᵀ⁻¹ ∈ W := by
  obtain ⟨S,hs,hi,hb⟩ := symmetrize A
  have h₁ := symmDiag W hu hl (A * S) hb (by rw [det_mul]; exact ha.mul hi)
  have h₂ := symmDiag W hu hl S⁻¹ (by rw [transpose_nonsing_inv, hs])
    (S.isUnit_nonsing_inv_det hi)
  have hh := W.mul_mem h₁ h₂
  rw [fromBlocks_multiply, S.nonsing_inv_nonsing_inv hi, ← hb, transpose_mul, hs,
    Matrix.mul_inv_rev] at hh
  rw [transpose_mul, hs] at hb
  simpa [hb, S.mul_nonsing_inv_cancel_right _ hi, S.nonsing_inv_mul_cancel_right _ hi] using hh

private theorem pivoted (W : Submonoid (Full K))
    (hu : ∀ S : Block K, Sᵀ = S → fromBlocks 1 S 0 1 ∈ W)
    (hl : ∀ S : Block K, Sᵀ = S → fromBlocks 1 0 S 1 ∈ W)
    (A B C D : Block K) (h : fromBlocks A B C D ∈ symplecticGroup (Fin 2) K)
    (ha : IsUnit A.det) : fromBlocks A B C D ∈ W := by
  obtain ⟨hC,hB,hD,_⟩ := spData A B C D h
  have hat := A.isUnit_det_transpose ha
  have hL : (C * A⁻¹)ᵀ = C * A⁻¹ := by
    have hh := congrArg (fun X => Aᵀ⁻¹ * X * A⁻¹) hC
    rw [Aᵀ.nonsing_inv_mul_cancel_left _ hat, ← Matrix.mul_assoc,
      A.mul_nonsing_inv_cancel_right _ ha] at hh
    rw [transpose_mul, transpose_nonsing_inv, hh]
  have hR : (A⁻¹ * B)ᵀ = A⁻¹ * B := by
    have hh := congrArg (fun X => A⁻¹ * X * Aᵀ⁻¹) hB
    rw [A.nonsing_inv_mul_cancel_left _ ha, ← Matrix.mul_assoc,
      Aᵀ.mul_nonsing_inv_cancel_right _ hat] at hh
    rw [transpose_mul, transpose_nonsing_inv, hh]
  have he : C * A⁻¹ * B + Aᵀ⁻¹ = D := by
    conv_rhs => rw [← Aᵀ.nonsing_inv_mul_cancel_left D hat, hD, Matrix.mul_add, mul_one]
    rw [← hL, transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc, add_comm]
  have hm := W.mul_mem (hl _ hL) (W.mul_mem (allDiag W hu hl A ha) (hu _ hR))
  simpa [fromBlocks_multiply, A.mul_nonsing_inv_cancel_left _ ha,
    A.nonsing_inv_mul_cancel_right _ ha, he] using hm

private theorem generate (h2 : (2 : K) ≠ 0) (W : Submonoid (Full K))
    (hu : ∀ S : Block K, Sᵀ = S → fromBlocks 1 S 0 1 ∈ W)
    (hl : ∀ S : Block K, Sᵀ = S → fromBlocks 1 0 S 1 ∈ W)
    (M : Full K) (h : M ∈ symplecticGroup (Fin 2) K) : M ∈ W := by
  rw [← M.fromBlocks_toBlocks] at h ⊢
  generalize M.toBlocks₁₁ = A, M.toBlocks₁₂ = B, M.toBlocks₂₁ = C, M.toBlocks₂₂ = D at *
  obtain ⟨hAC,_,_,hi⟩ := spData A B C D h
  obtain ⟨S,hS,hunit⟩ := pivot h2 _ _ _ _ hAC hi
  have h' := (symplecticGroup (Fin 2) K).mul_mem (upperSympUnip S hS).2 h
  change fromBlocks 1 S 0 1 * fromBlocks A B C D ∈ _ at h'
  simp only [fromBlocks_multiply, Matrix.one_mul, zero_mul, zero_add] at h'
  have h'' := W.mul_mem (hu (-S) (by rw [transpose_neg,hS]))
    (pivoted W hu hl _ _ _ _ h' hunit)
  simpa [fromBlocks_multiply] using h''

private theorem groupGenerate (h2 : (2 : K) ≠ 0)
    (H : Subgroup (symplecticGroup (Fin 2) K))
    (hu : ∀ S : Block K, ∀ hS : Sᵀ = S, upperSympUnip S hS ∈ H)
    (hl : ∀ S : Block K, ∀ hS : Sᵀ = S, lowerSympUnip S hS ∈ H) :
    H = ⊤ := by
  let W := H.toSubmonoid.map (symplecticGroup (Fin 2) K).subtype
  refine top_unique (fun M _ => ?_)
  obtain ⟨m,hm,he⟩ := generate h2 W
    (fun S hS => ⟨upperSympUnip S hS, hu _ hS, rfl⟩)
    (fun S hS => ⟨lowerSympUnip S hS, hl _ hS, rfl⟩) M.1 M.2
  have hh : m = M := Subtype.ext he
  exact hh ▸ (show m ∈ H from hm)

private def dilation (a : K) (ha : a ≠ 0) : symplecticGroup (Fin 2) K :=
  ⟨fromBlocks (a • (1 : Block K)) 0 0 (a⁻¹ • (1 : Block K)), by
    simp [SymplecticGroup.mem_iff, J, fromBlocks_multiply, fromBlocks_transpose,
      smul_smul, ha]⟩

private theorem balance (a : K) (ha : a ≠ 0) (hsq : a ^ 2 ≠ 1) (S : Block K) :
    a • ((a ^ 2 - 1)⁻¹ • S) = a⁻¹ • ((a ^ 2 - 1)⁻¹ • S + S) := by
  have he : a * (a^2 - 1)⁻¹ = a⁻¹ * (a^2 - 1)⁻¹ + a⁻¹ := by
    have hne := sub_ne_zero.mpr hsq
    field_simp
    ring
  rw [smul_add, smul_smul, smul_smul, he, add_smul]

private theorem commMem {G : Type*} [Group G] (x y z : G)
    (h : x * y = z * y * x) : z ∈ commutator G := by
  have hm : x * y * x⁻¹ * y⁻¹ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  rwa [h, mul_inv_cancel_right, mul_inv_cancel_right] at hm

theorem perfect (h2 : (2 : K) ≠ 0) (a : K) (ha : a ≠ 0) (hsq : a ^ 2 ≠ 1) :
    Group.IsPerfect (symplecticGroup (Fin 2) K) := by
  constructor
  apply groupGenerate h2
  · intro S hS
    have ht : ((a ^ 2 - 1)⁻¹ • S)ᵀ = (a ^ 2 - 1)⁻¹ • S := by rw [transpose_smul,hS]
    apply commMem (dilation a ha) (upperSympUnip _ ht)
    apply Subtype.ext
    change (dilation _ ha).1 * (upperSympUnip _ ht).1 =
      (upperSympUnip _ hS).1 * (upperSympUnip _ ht).1 * (dilation _ ha).1
    simp [dilation, upperSympUnip, fromBlocks_multiply]
    rw [smul_comm, balance a ha hsq S, smul_add]
  · intro S hS
    have ht : ((a ^ 2 - 1)⁻¹ • S)ᵀ = (a ^ 2 - 1)⁻¹ • S := by rw [transpose_smul,hS]
    apply commMem (dilation a⁻¹ (inv_ne_zero ha)) (lowerSympUnip _ ht)
    apply Subtype.ext
    change (dilation _ (inv_ne_zero ha)).1 * (lowerSympUnip _ ht).1 =
      (lowerSympUnip _ hS).1 * (lowerSympUnip _ ht).1 * (dilation _ (inv_ne_zero ha)).1
    simp [dilation, lowerSympUnip, fromBlocks_multiply]
    rw [smul_comm, balance a ha hsq S, smul_add, add_comm]

private theorem half (h2 : (2 : K) ≠ 0) (S : Block K) :
    (2 : K)⁻¹ • S + (2 : K)⁻¹ • S = S := by
  rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]

theorem anti (K : Type*) [Field K] :
    (antiSympInv4 K).1 * J (Fin 2) K * (antiSympInv4 K).1ᵀ = -J (Fin 2) K := by
  simp [antiSympInv4, J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_neg]

theorem persist (h2 : (2 : K) ≠ 0) : (sp4ToGL4 K).range ≤ conjProducts (antiSympInv4 K) := by
  have hc : antiSympInv4 K * antiSympInv4 K = 1 := by
    apply Units.ext
    simp [antiSympInv4, fromBlocks_multiply, fromBlocks_one]
  rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap]
  apply le_of_eq
  symm
  apply groupGenerate h2
  · intro S hS
    have ht : ((2 : K)⁻¹ • S)ᵀ = (2 : K)⁻¹ • S := by rw [transpose_smul, hS]
    apply pairOfConj (antiSympInv4 K) hc (sp4ToGL4 K (upperSympUnip _ ht))
    apply Units.ext
    simp [sp4ToGL4, antiSympInv4, upperSympUnip, fromBlocks_multiply]
    rw [← sub_eq_add_neg, ← neg_sub, ← eq_sub_of_add_eq (half h2 S)]
  · intro S hS
    have ht : ((2 : K)⁻¹ • S)ᵀ = (2 : K)⁻¹ • S := by rw [transpose_smul, hS]
    apply pairOfConj (antiSympInv4 K) hc (sp4ToGL4 K (lowerSympUnip _ ht))
    apply Units.ext
    simp [sp4ToGL4, antiSympInv4, lowerSympUnip, fromBlocks_multiply]
    rw [← sub_eq_add_neg, ← eq_sub_of_add_eq (half h2 S)]

theorem persistInWithConj {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    sp4InWithConj K ≤ conjProducts (sp4ConjElem K) := by
  have hc : sp4ConjElem K * sp4ConjElem K = 1 := by
    apply Subtype.ext; apply Units.ext
    simp [sp4ConjElem, antiSympInv4, fromBlocks_multiply, fromBlocks_one]
  let φ : symplecticGroup (Fin 2) K →* sp4WithConj K :=
    (sp4ToGL4 K).codRestrict (sp4WithConj K) (fun g => Subgroup.mem_sup_left ⟨g, rfl⟩)
  have hle : φ.range ≤ conjProducts (sp4ConjElem K) := by
    rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap]
    apply le_of_eq; symm
    apply groupGenerate h2
    · intro S hS
      have ht : ((2 : K)⁻¹ • S)ᵀ = (2 : K)⁻¹ • S := by rw [transpose_smul, hS]
      apply pairOfConj (sp4ConjElem K) hc (φ (upperSympUnip _ ht))
      apply Subtype.ext; apply Units.ext
      simp [φ, sp4ConjElem, sp4ToGL4, antiSympInv4, upperSympUnip, fromBlocks_multiply]
      rw [← sub_eq_add_neg, ← neg_sub, ← eq_sub_of_add_eq (half h2 S)]
    · intro S hS
      have ht : ((2 : K)⁻¹ • S)ᵀ = (2 : K)⁻¹ • S := by rw [transpose_smul, hS]
      apply pairOfConj (sp4ConjElem K) hc (φ (lowerSympUnip _ ht))
      apply Subtype.ext; apply Units.ext
      simp [φ, sp4ConjElem, sp4ToGL4, antiSympInv4, lowerSympUnip, fromBlocks_multiply]
      rw [← sub_eq_add_neg, ← eq_sub_of_add_eq (half h2 S)]
  intro x hx
  rcases hx with ⟨A, hA⟩
  have hx' : x = φ A := Subtype.ext hA.symm
  rw [hx']
  exact hle ⟨A, rfl⟩

end SympReduction
open Matrix

private theorem separateSL {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (sl2ToGL2 K).range ≤ conjProducts (conjDiag2 K) := by
  have hc : conjDiag2 K * conjDiag2 K = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjDiag2]
  rintro _ ⟨A,rfl⟩
  refine Matrix.SL2.transvection_induction
    (fun X => sl2ToGL2 K X ∈ conjProducts (conjDiag2 K)) ?_ ?_ A
  · intro i j hij t
    apply pairOfConj _ hc (sl2ToGL2 K (SpecialLinearGroup.transvection hij (t / 2)))
    apply Units.ext
    simp only [Units.val_mul]
    change (SpecialLinearGroup.transvection hij (t / 2)).1 * (conjDiag2 K).1 =
      (SpecialLinearGroup.transvection hij t).1 * (conjDiag2 K).1 *
      (SpecialLinearGroup.transvection hij (t / 2)).1
    ext r s
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      fin_cases r <;> fin_cases s <;>
        simp [SpecialLinearGroup.transvection_coe, conjDiag2, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.single_apply]
      field_simp
      ring
  · intro X Y hX hY
    rw [map_mul]
    exact Subgroup.mul_mem _ hX hY

private theorem separateSLInWithConj {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    sl2InWithConj K ≤ conjProducts (sl2ConjElem K) := by
  have hc : sl2ConjElem K * sl2ConjElem K = 1 := by
    apply Subtype.ext; apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2ConjElem, conjDiag2]
  let φ : SpecialLinearGroup (Fin 2) K →* sl2WithConj K :=
    (sl2ToGL2 K).codRestrict (sl2WithConj K) (fun g => Subgroup.mem_sup_left ⟨g, rfl⟩)
  intro x hx
  rcases hx with ⟨A, hA⟩
  have hx' : x = φ A := Subtype.ext hA.symm
  rw [hx']
  refine Matrix.SL2.transvection_induction
    (fun X => φ X ∈ conjProducts (sl2ConjElem K)) ?_ ?_ A
  · intro i j hij t
    apply pairOfConj _ hc (φ (SpecialLinearGroup.transvection hij (t / 2)))
    apply Subtype.ext; apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul]
    change (SpecialLinearGroup.transvection hij (t / 2)).1 * (conjDiag2 K).1 =
      (SpecialLinearGroup.transvection hij t).1 * (conjDiag2 K).1 *
      (SpecialLinearGroup.transvection hij (t / 2)).1
    ext r s
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      fin_cases r <;> fin_cases s <;>
        simp [SpecialLinearGroup.transvection_coe, conjDiag2, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.single_apply]
      field_simp
      ring
  · intro X Y hX hY
    rw [map_mul]
    exact Subgroup.mul_mem _ hX hY

private theorem separateTwoSLInWithConj {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (sl2InWithConj K).prod (sl2InWithConj K) ≤
      conjProducts (sl2ConjElem K, sl2ConjElem K) := by
  have h1 : sl2InWithConj K ≤ conjProducts (sl2ConjElem K) := separateSLInWithConj h2
  have hc : sl2ConjElem K * sl2ConjElem K = 1 := by
    apply Subtype.ext; apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2ConjElem, conjDiag2]
  have hleft : conjProducts (sl2ConjElem K) ≤
      (conjProducts (sl2ConjElem K, sl2ConjElem K)).comap
        (MonoidHom.inl (sl2WithConj K) (sl2WithConj K)) := by
    unfold conjProducts
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨g, h, rfl⟩
    change ((g * sl2ConjElem K * g⁻¹) * (h * sl2ConjElem K * h⁻¹), (1 : sl2WithConj K)) ∈
      Subgroup.normalClosure _
    refine Subgroup.subset_normalClosure ⟨(g, 1), (h, 1), ?_⟩
    apply Prod.ext
    · rfl
    · simp [hc]
  have hright : conjProducts (sl2ConjElem K) ≤
      (conjProducts (sl2ConjElem K, sl2ConjElem K)).comap
        (MonoidHom.inr (sl2WithConj K) (sl2WithConj K)) := by
    unfold conjProducts
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨g, h, rfl⟩
    change ((1 : sl2WithConj K), (g * sl2ConjElem K * g⁻¹) * (h * sl2ConjElem K * h⁻¹)) ∈
      Subgroup.normalClosure _
    refine Subgroup.subset_normalClosure ⟨(1, g), (1, h), ?_⟩
    apply Prod.ext
    · simp [hc]
    · rfl
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hxy : (x, y) = (x, (1 : sl2WithConj K)) * ((1 : sl2WithConj K), y) := by
    apply Prod.ext <;> simp
  rw [hxy]
  exact Subgroup.mul_mem _ (hleft (h1 hx)) (hright (h1 hy))

private theorem swapPersistence (D : Type*) [Group D] [Group.IsPerfect D] :
    (SemidirectProduct.inl : D × D →* ExchangedPair D).range ≤
      conjProducts (exchangeInvolution D) := by
  let L := (SemidirectProduct.inl : D × D →* ExchangedPair D).comp (MonoidHom.inl D D)
  let R := (SemidirectProduct.inl : D × D →* ExchangedPair D).comp (MonoidHom.inr D D)
  let t := exchangeInvolution D
  have ht : t * t = 1 := by
    unfold t exchangeInvolution
    rw [← map_mul, show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
      from by decide, map_one]
  have hswap (x : D) : t * L x * t⁻¹ = R x := by
    change SemidirectProduct.inr _ * SemidirectProduct.inl (x, (1 : D)) *
      (SemidirectProduct.inr _ : ExchangedPair D)⁻¹ = SemidirectProduct.inl (1,x)
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    rfl
  have hp : Group.IsPerfect L.range := Group.IsPerfect.range L
  have he : L.range ⊔ R.range ≤ conjProducts t := by
    apply exchange t ht
    · intro x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y,(hswap y).symm⟩
      · rintro ⟨y,hy⟩
        rw [← hswap] at hy
        exact ⟨y,mul_left_cancel (mul_right_cancel hy)⟩
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      change SemidirectProduct.inl (x,1) * SemidirectProduct.inl (1,y) =
        (SemidirectProduct.inl (1,y) : ExchangedPair D) * SemidirectProduct.inl (x,1)
      rw [← map_mul, ← map_mul]
      simp
  rintro _ ⟨⟨x,y⟩,rfl⟩
  have hxy : (SemidirectProduct.inl (x,y) : ExchangedPair D) = L x * R y := by
    change _ = SemidirectProduct.inl (x,1) * SemidirectProduct.inl (1,y)
    rw [← map_mul]
    simp
  rw [hxy]
  exact he (Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨x,rfl⟩) (Subgroup.mem_sup_right ⟨y,rfl⟩))

private theorem nonzeroMod {p n : ℕ} (h : 0 < n) (h' : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h h'

theorem lem_2_1_conjugation_persistence_and_local_lift_proved :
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
      ((p : ZMod q) ≠ 0 ∧ (p : ZMod q) ≠ -(p : ZMod q))) := by
  refine ⟨fun _ _ => products_le, fun _ _ P W H _ => abelianStep P W H,
    fun _ _ c hc P Q _ => exchange c hc P Q, fun _ _ => rootGroups, ?_, ?_, ?_⟩
  · rintro K _ h2 ⟨a,ha,hsq⟩
    have hP : Group.IsPerfect (SpecialLinearGroup (Fin 2) K) :=
      ⟨Matrix.SL2.commutator_eq_top ha hsq⟩
    exact ⟨hP, separateSLInWithConj h2, separateTwoSLInWithConj h2, swapPersistence _⟩
  · rintro K _ h2 ⟨a,ha,hsq⟩
    exact ⟨SympReduction.anti K, SympReduction.perfect h2 a ha hsq, SympReduction.persistInWithConj h2⟩
  · intro p q hp hq h2 hpq hs hr
    have : Fact q.Prime := ⟨hq⟩
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hlt : (p : ℝ) < Real.sqrt q := Real.lt_sqrt_of_sq_lt (by exact_mod_cast hs)
    have hpn := nonzeroMod hp.pos hpq
    refine ⟨⟨hpos,by linarith⟩, ⟨?_,?_⟩, hpn, ?_⟩
    · rw [hr, ZMod.natCast_self, map_zero, map_neg, map_one]
      ring
    · intro he
      apply nonzeroMod (by decide : 0 < 2) h2
      rw [Nat.cast_two, ← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]
      exact he
    · intro he
      have hn : (2 : ZMod q) ≠ 0 := by simpa using nonzeroMod (by decide : 0 < 2) (h2.trans hpq)
      exact mul_ne_zero hn hpn (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact he)

end AbSurfStrongTate
