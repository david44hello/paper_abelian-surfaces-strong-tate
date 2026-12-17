-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Proofs for Sections 1.3 and 5.3 (`MonodromyAndDet`)

Unconditional proofs of:
1. Uniqueness of tempered monodromy string multiplicities from the semisimplified Weil support.
2. The cyclic block-shift Frobenius determinant identity `det (I - X Φ(f, A)) = det (I - X^{f+1} A)`.
-/

public section

open scoped BigOperators Matrix

namespace AbSurfStrongTate

private lemma mem_stringExponents_le {a : ℕ} {z : ℤ} (hz : z ∈ stringExponents a) :
    z ≤ (a : ℤ) - 1 := by
  simp only [stringExponents, Multiset.mem_map, Finset.mem_val, Finset.mem_range] at hz
  rcases hz with ⟨k, _, rfl⟩
  omega

private lemma count_top_stringExponents {a : ℕ} (ha : 0 < a) :
    Multiset.count ((a : ℤ) - 1) (stringExponents a) = 1 := by
  have h1 : stringExponents a =
      ((Finset.range a).image (fun k : ℕ => ((a : ℤ) - 1) - 2 * (k : ℤ))).val := by
    unfold stringExponents
    rw [Finset.image_val_of_injOn]
    intro x _ y _ hxy
    dsimp only at hxy
    have hxy' : (x : ℤ) = (y : ℤ) := by omega
    exact Int.ofNat.inj hxy'
  rw [h1]
  have hmem : ((a : ℤ) - 1) ∈ (Finset.range a).image (fun k : ℕ => ((a : ℤ) - 1) - 2 * (k : ℤ)) := by
    rw [Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr ha, by simp⟩
  exact Multiset.count_eq_one_of_mem (Finset.nodup _) hmem

private lemma count_above_stringExponents {a : ℕ} {z : ℤ} (hz : (a : ℤ) - 1 < z) :
    Multiset.count z (stringExponents a) = 0 := by
  rw [Multiset.count_eq_zero]
  intro hmem
  have := mem_stringExponents_le hmem
  omega

private lemma count_weilSupport_top (m : ℕ →₀ ℕ) (M : ℕ)
    (hm : ∀ a ∈ m.support, 0 < a ∧ a ≤ M + 1) :
    Multiset.count (M : ℤ) (weilSupport m) = m (M + 1) := by
  unfold weilSupport Finsupp.sum
  rw [Multiset.count_sum']
  have hterm : ∀ a ∈ m.support,
      Multiset.count (M : ℤ) (m a • stringExponents a) =
        if a = M + 1 then m (M + 1) else 0 := by
    intro a ha
    have ⟨hpos, hle⟩ := hm a ha
    rw [Multiset.count_nsmul]
    split_ifs with heq
    · subst heq
      have htop := count_top_stringExponents (Nat.succ_pos M)
      have hcast : ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) := by omega
      rw [hcast] at htop
      rw [htop, mul_one]
    · have hlt : (a : ℤ) - 1 < (M : ℤ) := by omega
      rw [count_above_stringExponents hlt, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : M + 1 ∈ m.support
  · simp [hmem]
  · have hzero : m (M + 1) = 0 := by
      simpa [Finsupp.mem_support_iff] using hmem
    simp [hzero]

private lemma weilSupport_eq_add_erase (m : ℕ →₀ ℕ) (a : ℕ) :
    weilSupport m = m a • stringExponents a + weilSupport (m.erase a) := by
  unfold weilSupport
  have hsplit : m = Finsupp.single a (m a) + m.erase a := (Finsupp.single_add_erase a m).symm
  conv_lhs => rw [hsplit]
  rw [Finsupp.sum_add_index]
  · simp [Finsupp.sum_single_index]
  · intro x _; simp
  · intro x _ b₁ b₂; rw [add_nsmul]

private lemma weilSupport_inj_aux :
    ∀ (N : ℕ) (m₁ m₂ : ℕ →₀ ℕ),
      (∀ a ∈ m₁.support, 0 < a ∧ a ≤ N) →
      (∀ a ∈ m₂.support, 0 < a ∧ a ≤ N) →
      weilSupport m₁ = weilSupport m₂ → m₁ = m₂
  | 0, m₁, m₂, h₁, h₂, _ => by
    ext a
    have ha1 : a ∉ m₁.support := fun h => by have := (h₁ a h); omega
    have ha2 : a ∉ m₂.support := fun h => by have := (h₂ a h); omega
    simp only [Finsupp.mem_support_iff, not_not] at ha1 ha2
    rw [ha1, ha2]
  | M + 1, m₁, m₂, h₁, h₂, hEq => by
    have htop : m₁ (M + 1) = m₂ (M + 1) := by
      rw [← count_weilSupport_top m₁ M h₁, ← count_weilSupport_top m₂ M h₂, hEq]
    have herase : weilSupport (m₁.erase (M + 1)) = weilSupport (m₂.erase (M + 1)) := by
      have e1 := weilSupport_eq_add_erase m₁ (M + 1)
      have e2 := weilSupport_eq_add_erase m₂ (M + 1)
      rw [hEq, htop] at e1
      exact add_left_cancel (e1.symm.trans e2)
    have h1' : ∀ a ∈ (m₁.erase (M + 1)).support, 0 < a ∧ a ≤ M := by
      intro a ha
      rw [Finsupp.support_erase, Finset.mem_erase] at ha
      have := h₁ a ha.2
      omega
    have h2' : ∀ a ∈ (m₂.erase (M + 1)).support, 0 < a ∧ a ≤ M := by
      intro a ha
      rw [Finsupp.support_erase, Finset.mem_erase] at ha
      have := h₂ a ha.2
      omega
    have heq_erase : m₁.erase (M + 1) = m₂.erase (M + 1) :=
      weilSupport_inj_aux M (m₁.erase (M + 1)) (m₂.erase (M + 1)) h1' h2' herase
    ext a
    by_cases ha : a = M + 1
    · subst ha; exact htop
    · have := congr_arg (fun f : ℕ →₀ ℕ => f a) heq_erase
      simpa [Finsupp.erase_ne ha] using this

theorem weilSupport_injective (m₁ m₂ : ℕ →₀ ℕ)
    (h₁ : ∀ a ∈ m₁.support, 0 < a) (h₂ : ∀ a ∈ m₂.support, 0 < a)
    (hEq : weilSupport m₁ = weilSupport m₂) : m₁ = m₂ := by
  let N := (m₁.support ∪ m₂.support).sup id
  refine weilSupport_inj_aux N m₁ m₂ ?_ ?_ hEq
  · intro a ha
    refine ⟨h₁ a ha, ?_⟩
    exact Finset.le_sup (f := id) (Finset.mem_union_left _ ha)
  · intro a ha
    refine ⟨h₂ a ha, ?_⟩
    exact Finset.le_sup (f := id) (Finset.mem_union_right _ ha)

/-! ### Part 2: Generalized Cyclic Block-Shift Determinant Identity -/

private def shiftDetMat {S : Type*} [CommRing S] (x : S) (f n : ℕ)
    (P : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin (f + 1) × Fin n) (Fin (f + 1) × Fin n) S :=
  fun ⟨i, r⟩ ⟨j, c⟩ =>
    (if i = j ∧ r = c then (1 : S) else 0) -
    (if i.val + 1 = j.val ∧ r = c then x else 0) -
    (if i.val = f ∧ j.val = 0 then P r c else 0)

private def splitFirstBlock (f n : ℕ) :
    Fin n ⊕ (Fin (f + 1) × Fin n) ≃ Fin (f + 2) × Fin n where
  toFun
    | Sum.inl r => (0, r)
    | Sum.inr (i, r) => (i.succ, r)
  invFun p :=
    Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  left_inv
    | Sum.inl r => by simp
    | Sum.inr (i, r) => by simp
  right_inv p := by
    rcases p with ⟨i, r⟩
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

private lemma det_shiftDetMat {S : Type*} [CommRing S] (x : S) :
    ∀ (f n : ℕ) (P : Matrix (Fin n) (Fin n) S),
      Matrix.det (shiftDetMat x f n P) = Matrix.det ((1 : Matrix (Fin n) (Fin n) S) - x ^ f • P)
  | 0, n, P => by
    let e : Fin 1 × Fin n ≃ Fin n :=
      { toFun := Prod.snd
        invFun := fun r => (0, r)
        left_inv := fun ⟨i, r⟩ => by fin_cases i; rfl
        right_inv := fun _ => rfl }
    rw [← Matrix.det_reindex_self e]
    congr 1
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
      shiftDetMat, pow_zero, one_smul, Matrix.sub_apply, Matrix.one_apply]
    simp [eq_comm]
  | f + 1, n, P => by
    let B : Matrix (Fin n) (Fin (f + 1) × Fin n) S :=
      fun r ⟨j, c⟩ => if j = 0 ∧ r = c then -x else 0
    let C : Matrix (Fin (f + 1) × Fin n) (Fin n) S :=
      fun ⟨i, r⟩ c => if i.val = f then -P r c else 0
    let D : Matrix (Fin (f + 1) × Fin n) (Fin (f + 1) × Fin n) S :=
      fun ⟨i, r⟩ ⟨j, c⟩ =>
        (if i = j ∧ r = c then (1 : S) else 0) -
        (if i.val + 1 = j.val ∧ r = c then x else 0)
    rw [← Matrix.det_reindex_self (splitFirstBlock f n).symm]
    have hre : Matrix.reindex (splitFirstBlock f n).symm (splitFirstBlock f n).symm
        (shiftDetMat x (f + 1) n P) =
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) S) B C D := by
      ext a b
      rcases a with r | ⟨i, r⟩ <;> rcases b with c | ⟨j, c⟩
      · simp [Matrix.reindex_apply, splitFirstBlock, shiftDetMat, Matrix.one_apply]
      · have h0 : (0 : Fin (f + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        rw [Matrix.fromBlocks_apply₁₂]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          splitFirstBlock, Equiv.coe_fn_mk, shiftDetMat, B, h0, false_and, ↓reduceIte,
          Fin.val_zero, zero_add, Fin.val_succ, zero_sub,
          Nat.zero_ne_add_one, sub_zero]
        by_cases hj : j = 0
        · subst hj; by_cases hrc : r = c <;> simp [hrc]
        · simp [hj]
      · have h0 : i.succ ≠ (0 : Fin (f + 2)) := Fin.succ_ne_zero i
        rw [Matrix.fromBlocks_apply₂₁]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          splitFirstBlock, Equiv.coe_fn_mk, shiftDetMat, C, h0, false_and, ↓reduceIte,
          Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero,
          Fin.val_succ, Nat.add_right_cancel_iff, and_true, zero_sub]
        split_ifs <;> simp
      · rw [Matrix.fromBlocks_apply₂₂]
        simp [Matrix.reindex_apply, splitFirstBlock, shiftDetMat, D]
    rw [hre, Matrix.det_fromBlocks_one₁₁]
    have hCB : D - C * B = shiftDetMat x f n (x • P) := by
      ext ⟨i, r⟩ ⟨j, c⟩
      change D (i, r) (j, c) - ∑ k : Fin n, C (i, r) k * B k (j, c) =
        shiftDetMat x f n (x • P) (i, r) (j, c)
      have hsum : (∑ k : Fin n, C (i, r) k * B k (j, c)) =
          if i.val = f ∧ j.val = 0 then x * P r c else 0 := by
        by_cases hj : j = 0
        · subst hj
          simp [C, B, mul_comm]
        · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          simp [B, hj, hj0]
      rw [hsum]
      simp [D, shiftDetMat]
    rw [hCB, det_shiftDetMat x f n (x • P), smul_smul, pow_succ]

theorem det_cyclicShiftMatrix {R : Type*} [CommRing R] (f n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    Matrix.det ((1 : Matrix (Fin (f + 1) × Fin n) (Fin (f + 1) × Fin n) (Polynomial R)) -
      (Polynomial.X : Polynomial R) • (cyclicShiftMatrix f n A).map Polynomial.C) =
    Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
      ((Polynomial.X : Polynomial R) ^ (f + 1)) • A.map Polynomial.C) := by
  have hmat :
      (1 : Matrix (Fin (f + 1) × Fin n) (Fin (f + 1) × Fin n) (Polynomial R)) -
        (Polynomial.X : Polynomial R) • (cyclicShiftMatrix f n A).map Polynomial.C =
      shiftDetMat (Polynomial.X : Polynomial R) f n
        ((Polynomial.X : Polynomial R) • A.map Polynomial.C) := by
    apply Matrix.ext
    intro ⟨i, r⟩ ⟨j, c⟩
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      cyclicShiftMatrix, shiftDetMat, smul_eq_mul, Prod.mk.injEq]
    by_cases h1 : i.val + 1 = j.val
    · have hj : j.val ≠ 0 := by omega
      simp [h1, hj]
    · by_cases h2 : i.val = f ∧ j.val = 0
      · simp [h2.1, h2.2]
      · have hnot : ¬ (i.val = f ∧ j = 0) := fun ⟨a, b⟩ => h2 ⟨a, by simp [b]⟩
        simp [h1, hnot]
  rw [hmat, det_shiftDetMat, smul_smul, ← pow_succ]

theorem sec_1_3_monodromy_and_cyclic_det_proved :
    (∀ m₁ m₂ : ℕ →₀ ℕ,
      (∀ a ∈ m₁.support, 0 < a) →
      (∀ a ∈ m₂.support, 0 < a) →
      weilSupport m₁ = weilSupport m₂ → m₁ = m₂) ∧
    (∀ (R : Type*) [CommRing R] (f n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      Matrix.det ((1 : Matrix (Fin (f + 1) × Fin n) (Fin (f + 1) × Fin n) (Polynomial R)) -
        (Polynomial.X : Polynomial R) • (cyclicShiftMatrix f n A).map Polynomial.C) =
      Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) ^ (f + 1)) • A.map Polynomial.C)) :=
  ⟨weilSupport_injective, fun _ _ f n A => det_cyclicShiftMatrix f n A⟩

end AbSurfStrongTate
