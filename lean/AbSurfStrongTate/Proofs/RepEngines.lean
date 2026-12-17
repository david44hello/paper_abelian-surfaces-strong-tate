-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proofs for Sections 3.3, 4.2, 4.3, and 4.4 (`RepEngines`)

Unconditional proofs of:
1. Section 3.3 independent-`SL₂²` eigenvalue avoidance (forcing `χ = 1`).
2. Section 4.2 quaternionic Rosati orthogonal normalization, oddness (`b(t)² = 1`), and
   unconditional trace recovery `(4.4)`.
3. Section 4.3 absence of order-five elements in `PGL₂(ℚ(√(-d)))` and `GL₃(ℚ)`.
4. Section 4.4 exterior-square identities `(4.6)`, `(4.7)` (`Sp₄ → SO₅`), and rank-2/3
   splitting exclusion.
-/

public section

open scoped BigOperators Matrix

namespace AbSurfStrongTate

/-! ### Section 3.3: Independent-`SL₂²` Eigenvalue Avoidance -/

theorem sl2_pair_eigenvalue_avoidance {K : Type*} [Field K] [Infinite K]
    (A₁ A₂ : Matrix.GeneralLinearGroup (Fin 2) K) (c : K) :
    ∃ (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K),
      Matrix.det (c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) -
        kronecker2 (A₁.1 * g₁.1) (A₂.1 * g₂.1)) ≠ 0 := by
  classical
  let d₁ : K := A₁.1.det
  let d₂ : K := A₂.1.det
  have hd₁ : d₁ ≠ 0 := A₁.det.ne_zero
  have hd₂ : d₂ ≠ 0 := A₂.det.ne_zero
  let bad : Finset K :=
    if c = 0 then {0}
    else {0, c, d₂ / c, c / d₁, d₁ * d₂ / c}
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset bad
  have hu0 : u ≠ 0 := by
    intro h0; subst h0
    apply hu
    by_cases hc : c = 0 <;> simp [bad, hc]
  let D₁ : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, d₁]
  let D₂ : Matrix (Fin 2) (Fin 2) K := !![u, 0; 0, d₂ * u⁻¹]
  have hD₁_det : D₁.det = d₁ := by simp [D₁, Matrix.det_fin_two]
  have hD₂_det : D₂.det = d₂ := by
    simp only [D₂, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
    field_simp [hu0]
  have hA₁inv_det : A₁.inv.det = d₁⁻¹ := by
    have h1 : A₁.1.det * A₁.inv.det = 1 := by
      rw [← Matrix.det_mul, A₁.val_inv, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_right h1
  have hA₂inv_det : A₂.inv.det = d₂⁻¹ := by
    have h2 : A₂.1.det * A₂.inv.det = 1 := by
      rw [← Matrix.det_mul, A₂.val_inv, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_right h2
  let g₁ : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨A₁.inv * D₁, by rw [Matrix.det_mul, hA₁inv_det, hD₁_det, inv_mul_cancel₀ hd₁]⟩
  let g₂ : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨A₂.inv * D₂, by rw [Matrix.det_mul, hA₂inv_det, hD₂_det, inv_mul_cancel₀ hd₂]⟩
  refine ⟨g₁, g₂, ?_⟩
  have hM₁ : A₁.1 * g₁.1 = D₁ := by
    change A₁.1 * (A₁.inv * D₁) = D₁
    rw [← Matrix.mul_assoc, A₁.val_inv, Matrix.one_mul]
  have hM₂ : A₂.1 * g₂.1 = D₂ := by
    change A₂.1 * (A₂.inv * D₂) = D₂
    rw [← Matrix.mul_assoc, A₂.val_inv, Matrix.one_mul]
  rw [hM₁, hM₂]
  let diagVals : Fin 2 × Fin 2 → K := fun p =>
    c - D₁ p.1 p.1 * D₂ p.2 p.2
  have hdiag :
      c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) - kronecker2 D₁ D₂ =
      Matrix.diagonal diagVals := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, kronecker2,
      Matrix.diagonal_apply, diagVals, smul_eq_mul, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [D₁, D₂]
  rw [hdiag, Matrix.det_diagonal]
  rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [diagVals, D₁, D₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  have hf1 : c - u ≠ 0 := by
    intro h; have hcu : u = c := by linear_combination -h
    by_cases hc : c = 0
    · exact hu0 (hcu.trans hc)
    · apply hu; simp [bad, hc, hcu]
  have hf2 : c - d₂ * u⁻¹ ≠ 0 := by
    intro h
    by_cases hc : c = 0
    · rw [hc, zero_sub, neg_eq_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact hd₂ h
      · exact hu0 (inv_eq_zero.mp h)
    · have huc : u = d₂ / c := by
        have h1 : c * u = d₂ := by
          have := congr_arg (· * u) (sub_eq_zero.mp h)
          simpa [mul_assoc, inv_mul_cancel₀ hu0] using this
        exact (eq_div_iff hc).mpr (by linear_combination h1)
      apply hu; simp [bad, hc, huc]
  have hf3 : c - d₁ * u ≠ 0 := by
    intro h
    by_cases hc : c = 0
    · rw [hc, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.elim hd₁ hu0
    · have huc : u = c / d₁ := by
        have h1 : d₁ * u = c := (sub_eq_zero.mp h).symm
        exact (eq_div_iff hd₁).mpr (by linear_combination h1)
      apply hu; simp [bad, hc, huc]
  have hf4 : c - d₁ * (d₂ * u⁻¹) ≠ 0 := by
    intro h
    by_cases hc : c = 0
    · rw [hc, zero_sub, neg_eq_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact hd₁ h
      · rcases mul_eq_zero.mp h with h2 | h2
        · exact hd₂ h2
        · exact hu0 (inv_eq_zero.mp h2)
    · have huc : u = d₁ * d₂ / c := by
        have h1 : c * u = d₁ * d₂ := by
          have := congr_arg (· * u) (sub_eq_zero.mp h)
          simpa [mul_assoc, inv_mul_cancel₀ hu0] using this
        exact (eq_div_iff hc).mpr (by linear_combination h1)
      apply hu; simp [bad, hc, huc]
  exact mul_ne_zero (mul_ne_zero hf1 hf2) (mul_ne_zero hf3 hf4)

/-! ### Section 4.2: Quaternionic Rosati Normalization, Oddness, and Trace Recovery -/

theorem rosati_orthogonal_norm (d P : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ)
    (hlam : 0 < lam) (hP : dᵀ * P * d = lam • P) :
    ((Real.sqrt lam)⁻¹ • d)ᵀ * P * ((Real.sqrt lam)⁻¹ • d) = P := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hP,
    smul_smul]
  have hsq : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ * lam = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hlam.le, inv_mul_cancel₀ hlam.ne']
  rw [hsq, one_smul]

theorem real_det_neg_one_sq_pos (Q : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (hdet : Q.det = -1) (hsq : Q * Q = s • 1) : 0 < s := by
  have h00 := congr_fun (congr_fun hsq 0) 0
  have h11 := congr_fun (congr_fun hsq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, smul_eq_mul, mul_one] at h00 h11
  simp only [Matrix.det_fin_two] at hdet
  nlinarith [sq_nonneg (Q 0 0 + Q 1 1)]

theorem quaternionic_trace_recovery {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (d : Matrix.GeneralLinearGroup (Fin 2) K) (b lam_sqrt : K)
    (Q : Matrix (Fin 2) (Fin 2) K) (hlam : lam_sqrt ≠ 0) :
    (b • Q).trace =
      (2 : K)⁻¹ * b * lam_sqrt *
        (kronecker2 d.inv (1 : Matrix (Fin 2) (Fin 2) K) *
          kronecker2 (lam_sqrt⁻¹ • d.1) Q).trace := by
  have hprod :
      kronecker2 d.inv (1 : Matrix (Fin 2) (Fin 2) K) *
        kronecker2 (lam_sqrt⁻¹ • d.1) Q =
      kronecker2 (lam_sqrt⁻¹ • (1 : Matrix (Fin 2) (Fin 2) K)) Q := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.mul_apply, kronecker2, Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hmul : ∀ m : Fin 2,
        (∑ n : Fin 2, d.inv i m * (if k = n then (1 : K) else 0) * (lam_sqrt⁻¹ * d.1 m j * Q n l)) =
        d.inv i m * (lam_sqrt⁻¹ * d.1 m j * Q k l) := by
      intro m
      rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [Ne.symm hnk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp_rw [hmul]
    have hfactor :
        (∑ m : Fin 2, d.inv i m * (lam_sqrt⁻¹ * d.1 m j * Q k l)) =
        lam_sqrt⁻¹ * (∑ m : Fin 2, d.inv i m * d.1 m j) * Q k l := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hfactor]
    have hid : (∑ m : Fin 2, d.inv i m * d.1 m j) = if i = j then 1 else 0 := by
      have := congr_fun (congr_fun d.inv_val i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    rw [hid]
  rw [hprod]
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, kronecker2,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, mul_one]
  field_simp [h2, hlam]
  ring

/-! ### Section 4.3: No Order-Five Elements in `PGL₂(ℚ(√(-d)))` and `GL₃(ℚ)` -/

private lemma isImagQuadElem_add {d : ℕ} {x y : ℂ}
    (hx : IsImagQuadElem d x) (hy : IsImagQuadElem d y) : IsImagQuadElem d (x + y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩

private lemma isImagQuadElem_sub {d : ℕ} {x y : ℂ}
    (hx : IsImagQuadElem d x) (hy : IsImagQuadElem d y) : IsImagQuadElem d (x - y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  exact ⟨a₁ - a₂, b₁ - b₂, by push_cast; ring⟩

private lemma sqrt_I_sq (d : ℕ) : ((Real.sqrt d : ℂ) * Complex.I) ^ 2 = -(d : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    Complex.ofReal_natCast, mul_neg_one]

private lemma isImagQuadElem_mul {d : ℕ} {x y : ℂ}
    (hx : IsImagQuadElem d x) (hy : IsImagQuadElem d y) : IsImagQuadElem d (x * y) := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * a₂ - (d : ℚ) * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
  push_cast
  linear_combination (b₁ : ℂ) * (b₂ : ℂ) * sqrt_I_sq d

private lemma isImagQuadElem_inv {d : ℕ} (hd : 0 < d) {x : ℂ}
    (hx : IsImagQuadElem d x) (hx0 : x ≠ 0) : IsImagQuadElem d x⁻¹ := by
  rcases hx with ⟨a, b, rfl⟩
  have hden_ne : (a ^ 2 + (d : ℚ) * b ^ 2 : ℚ) ≠ 0 := by
    intro h0
    have hdq : (0 : ℚ) < d := Nat.cast_pos.mpr hd
    have ha : a = 0 := by
      have : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact sq_eq_zero_iff.mp this
    have hb : b = 0 := by
      have : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact sq_eq_zero_iff.mp this
    apply hx0
    simp [ha, hb]
  refine ⟨a / (a ^ 2 + (d : ℚ) * b ^ 2), -b / (a ^ 2 + (d : ℚ) * b ^ 2), ?_⟩
  have hdenC : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2 * (d : ℂ)) ≠ 0 := by
    have : ((a ^ 2 + (d : ℚ) * b ^ 2 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
    convert this using 1; push_cast; ring
  apply inv_eq_of_mul_eq_one_right
  push_cast
  rw [show (a : ℂ) ^ 2 + (d : ℂ) * (b : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 * (d : ℂ) by ring]
  field_simp [hdenC]
  linear_combination -(b : ℂ) ^ 2 * sqrt_I_sq d

private lemma not_sq_eq_five_rat (q : ℚ) : q ^ 2 ≠ 5 := by
  intro h
  have hnum : (q.num : ℤ) ^ 2 = 5 * (q.den : ℤ) ^ 2 := by
    have h1 := congr_arg (fun r : ℚ => r * (q.den : ℚ) ^ 2) h
    have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have h2 : (q.num : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by
      calc (q.num : ℚ) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by rw [hq]
        _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
        _ = 5 * (q.den : ℚ) ^ 2 := h1
    exact_mod_cast h2
  have hnat : q.num.natAbs ^ 2 = 5 * q.den ^ 2 := by
    have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((5 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hnum
    exact Int.ofNat.inj h1
  have h5prime : Nat.Prime 5 := by decide
  have h5num : 5 ∣ q.num.natAbs := h5prime.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  rcases h5num with ⟨k, hk⟩
  have h5den2 : 5 ∣ q.den ^ 2 := by
    refine ⟨k ^ 2, ?_⟩
    rw [hk] at hnat
    linarith
  have h5den : 5 ∣ q.den := h5prime.dvd_of_dvd_pow h5den2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h5dvd1 : 5 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ h5den
  omega

private lemma mat2_pow_five {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    A ^ 5 = (A.trace ^ 4 - 3 * A.trace ^ 2 * A.det + A.det ^ 2) • A -
      (A.trace ^ 3 * A.det - 2 * A.trace * A.det ^ 2) • 1 := by
  have hCH : A ^ 2 = A.trace • A - A.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have h3 : A ^ 3 = (A.trace ^ 2 - A.det) • A - (A.trace * A.det) • 1 := by
    calc A ^ 3 = A ^ 2 * A := pow_succ A 2
      _ = (A.trace • A - A.det • 1) * A := by rw [hCH]
      _ = A.trace • (A ^ 2) - A.det • A := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_two]
      _ = A.trace • (A.trace • A - A.det • 1) - A.det • A := by rw [hCH]
      _ = (A.trace ^ 2 - A.det) • A - (A.trace * A.det) • 1 := by
          ext i j; simp; ring
  have h4 : A ^ 4 = (A.trace ^ 3 - 2 * A.trace * A.det) • A -
      (A.trace ^ 2 * A.det - A.det ^ 2) • 1 := by
    calc A ^ 4 = A ^ 3 * A := pow_succ A 3
      _ = ((A.trace ^ 2 - A.det) • A - (A.trace * A.det) • 1) * A := by rw [h3]
      _ = (A.trace ^ 2 - A.det) • (A ^ 2) - (A.trace * A.det) • A := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_two]
      _ = (A.trace ^ 2 - A.det) • (A.trace • A - A.det • 1) - (A.trace * A.det) • A := by rw [hCH]
      _ = (A.trace ^ 3 - 2 * A.trace * A.det) • A -
          (A.trace ^ 2 * A.det - A.det ^ 2) • 1 := by
          ext i j; simp; ring
  calc A ^ 5 = A ^ 4 * A := pow_succ A 4
    _ = ((A.trace ^ 3 - 2 * A.trace * A.det) • A -
          (A.trace ^ 2 * A.det - A.det ^ 2) • 1) * A := by rw [h4]
    _ = (A.trace ^ 3 - 2 * A.trace * A.det) • (A ^ 2) -
          (A.trace ^ 2 * A.det - A.det ^ 2) • A := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_two]
    _ = (A.trace ^ 3 - 2 * A.trace * A.det) • (A.trace • A - A.det • 1) -
          (A.trace ^ 2 * A.det - A.det ^ 2) • A := by rw [hCH]
    _ = (A.trace ^ 4 - 3 * A.trace ^ 2 * A.det + A.det ^ 2) • A -
          (A.trace ^ 3 * A.det - 2 * A.trace * A.det ^ 2) • 1 := by
        ext i j; simp; ring

theorem no_order_five_pgl2_imag_quad (d : ℕ) (hd : 0 < d)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (hA : ∀ i j, IsImagQuadElem d (A i j)) (hdet : A.det ≠ 0) (h5 : A ^ 5 = c • 1) :
    ∃ μ : ℂ, A = μ • 1 := by
  by_contra hns
  push Not at hns
  have hcoeff : A.trace ^ 4 - 3 * A.trace ^ 2 * A.det + A.det ^ 2 = 0 := by
    by_contra hne
    have h5' := mat2_pow_five A
    rw [h5] at h5'
    refine hns ((c + (A.trace ^ 3 * A.det - 2 * A.trace * A.det ^ 2)) /
      (A.trace ^ 4 - 3 * A.trace ^ 2 * A.det + A.det ^ 2)) ?_
    ext i j
    have hij := congr_fun (congr_fun h5' i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
    by_cases hije : i = j
    · simp only [hije, ↓reduceIte, mul_one] at hij ⊢
      exact (eq_div_iff hne).mpr (by linear_combination -hij)
    · simp only [hije, ↓reduceIte, mul_zero, sub_zero] at hij ⊢
      exact (mul_eq_zero.mp hij.symm).resolve_left hne
  let x : ℂ := A.trace ^ 2 * A.det⁻¹
  have hx_eq : x ^ 2 - 3 * x + 1 = 0 := by
    dsimp only [x]
    field_simp [hdet]
    linear_combination hcoeff
  have h2x : (2 * x - 3) ^ 2 = 5 := by linear_combination 4 * hx_eq
  have hx_im : x.im = 0 := by
    have him := congr_arg Complex.im h2x
    have hre := congr_arg Complex.re h2x
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero] at him hre
    have hmul : (2 * x.re - 3) * (2 * x.im) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hr | hi
    · exfalso
      nlinarith [sq_nonneg (2 * x.im)]
    · linarith
  have htr : IsImagQuadElem d A.trace := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    exact isImagQuadElem_add (hA 0 0) (hA 1 1)
  have hdt : IsImagQuadElem d A.det := by
    simp only [Matrix.det_fin_two]
    exact isImagQuadElem_sub (isImagQuadElem_mul (hA 0 0) (hA 1 1))
      (isImagQuadElem_mul (hA 0 1) (hA 1 0))
  have hx_iq : IsImagQuadElem d x := by
    dsimp only [x]
    rw [pow_two]
    exact isImagQuadElem_mul (isImagQuadElem_mul htr htr) (isImagQuadElem_inv hd hdt hdet)
  rcases hx_iq with ⟨q₁, q₂, hxq⟩
  have hq₂ : q₂ = 0 := by
    have him := congr_arg Complex.im hxq
    rw [hx_im] at him
    simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.mul_re,
      Complex.ratCast_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at him
    have hsqpos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have : (q₂ : ℝ) = 0 := by nlinarith
    exact_mod_cast this
  rw [hq₂, Rat.cast_zero, zero_mul, zero_mul, add_zero] at hxq
  rw [hxq] at h2x
  have hrat : (2 * q₁ - 3) ^ 2 = 5 := by exact_mod_cast h2x
  exact not_sq_eq_five_rat (2 * q₁ - 3) hrat

theorem no_order_five_gl3_rat (B : Matrix (Fin 3) (Fin 3) ℚ) (h5 : B ^ 5 = 1) : B = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let p : Polynomial ℚ := minpoly ℚ B
  have hp_dvd_char : p ∣ B.charpoly := Matrix.minpoly_dvd_charpoly B
  have hchar_ne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  have hp_deg : p.natDegree ≤ 3 := by
    calc p.natDegree ≤ B.charpoly.natDegree := Polynomial.natDegree_le_of_dvd hp_dvd_char hchar_ne
      _ = 3 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hp_dvd_x5 : p ∣ (Polynomial.X : Polynomial ℚ) ^ 5 - 1 := by
    apply minpoly.dvd ℚ B
    simp [h5]
  have hfactor : (Polynomial.X : Polynomial ℚ) ^ 5 - 1 =
      (Polynomial.X - 1) * Polynomial.cyclotomic 5 ℚ := by
    rw [Polynomial.cyclotomic_prime (R := ℚ) (p := 5)]
    simp [Finset.sum_range_succ]
    ring
  have hirr : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hcyc_deg : (Polynomial.cyclotomic 5 ℚ).natDegree = 4 := by
    rw [Polynomial.natDegree_cyclotomic]
    decide
  have hnotdvd : ¬ Polynomial.cyclotomic 5 ℚ ∣ p := by
    intro hdvd
    have hp_ne : p ≠ 0 := minpoly.ne_zero (Matrix.isIntegral B)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp_ne
    omega
  have hcop : IsCoprime (Polynomial.cyclotomic 5 ℚ) p :=
    hirr.coprime_iff_not_dvd.mpr hnotdvd
  have hp_dvd_lin : p ∣ Polynomial.X - 1 := by
    rw [hfactor] at hp_dvd_x5
    exact hcop.symm.dvd_of_dvd_mul_right hp_dvd_x5
  rcases hp_dvd_lin with ⟨q, hq⟩
  have heval := congr_arg (Polynomial.aeval B) hq
  simp only [map_sub, map_one, Polynomial.aeval_X, map_mul] at heval
  rw [minpoly.aeval ℚ B, zero_mul] at heval
  exact sub_eq_zero.mp heval

/-! ### Section 4.4: Exterior-Square Identities `(4.6)` and `(4.7)` and Splitting Exclusion -/

private lemma multiset_ofList_cons {α : Type*} (x : α) (xs : List α) :
    ((x :: xs : List α) : Multiset α) = {x} + (xs : Multiset α) := rfl

private lemma multiset_ofList_nil {α : Type*} : (([] : List α) : Multiset α) = 0 := rfl

theorem ext2_tensor_identity {R : Type*} [CommRing R] (α β u v : R) :
    ext2Multiset [α * u, α * v, β * u, β * v] =
      (sym2Multiset [u, v]).map ((α * β) * ·) +
      (sym2Multiset [α, β]).map ((u * v) * ·) := by
  simp only [ext2Multiset, sym2Multiset, List.map_cons, List.map_nil, add_zero,
    Multiset.map_add, multiset_ofList_cons, multiset_ofList_nil, Multiset.map_singleton]
  have h1 : α * u * (α * v) = u * v * (α * α) := by ring
  have h2 : α * u * (β * u) = α * β * (u * u) := by ring
  have h3 : α * u * (β * v) = α * β * (u * v) := by ring
  have h4 : α * v * (β * u) = u * v * (α * β) := by ring
  have h5 : α * v * (β * v) = α * β * (v * v) := by ring
  have h6 : β * u * (β * v) = u * v * (β * β) := by ring
  rw [h1, h2, h3, h4, h5, h6]
  ac_rfl

theorem sp4_so5_ext2_sym2_identity {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ext2Multiset [a * b, a * b⁻¹, a⁻¹ * b, a⁻¹ * b⁻¹, 1] =
      sym2Multiset [a, b, a⁻¹, b⁻¹] := by
  simp only [ext2Multiset, sym2Multiset, List.map_cons, List.map_nil, add_zero,
    multiset_ofList_cons, multiset_ofList_nil]
  have e1 : a * b * (a * b⁻¹) = a * a := by field_simp [hb]
  have e2 : a * b * (a⁻¹ * b) = b * b := by field_simp [ha]
  have e3 : a * b * (a⁻¹ * b⁻¹) = a * a⁻¹ := by field_simp [ha, hb]
  have e4 : a * b * 1 = a * b := by ring
  have e5 : a * b⁻¹ * (a⁻¹ * b) = b * b⁻¹ := by field_simp [ha, hb]
  have e6 : a * b⁻¹ * (a⁻¹ * b⁻¹) = b⁻¹ * b⁻¹ := by field_simp [ha]
  have e7 : a * b⁻¹ * 1 = a * b⁻¹ := by ring
  have e8 : a⁻¹ * b * (a⁻¹ * b⁻¹) = a⁻¹ * a⁻¹ := by field_simp [hb]
  have e9 : a⁻¹ * b * 1 = b * a⁻¹ := by ring
  have e10 : a⁻¹ * b⁻¹ * 1 = a⁻¹ * b⁻¹ := by ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  ac_rfl

theorem rank2_rank3_split_produces_one {K : Type*} [Field K]
    (w₁ w₂ w₃ w₄ w₅ : K) (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) :
    (1 : K) ∈ (ext2Multiset [w₁, w₂, w₃, w₄, w₅]).map ((w₁ * w₂)⁻¹ * ·) := by
  simp only [ext2Multiset, List.map_cons, List.map_nil, Multiset.map_add, Multiset.map_coe,
    Multiset.mem_add, Multiset.mem_coe, List.mem_cons]
  left; left
  exact (inv_mul_cancel₀ (mul_ne_zero h1 h2)).symm

theorem sec_3_3_and_4_2_4_4_representation_engines_proved :
    (∀ (K : Type*) [Field K] [Infinite K]
      (A₁ A₂ : Matrix.GeneralLinearGroup (Fin 2) K) (c : K),
      ∃ (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K),
        Matrix.det (c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) -
          kronecker2 (A₁.1 * g₁.1) (A₂.1 * g₂.1)) ≠ 0) ∧
    (∀ (d P : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      0 < lam → dᵀ * P * d = lam • P →
      ((Real.sqrt lam)⁻¹ • d)ᵀ * P * ((Real.sqrt lam)⁻¹ • d) = P) ∧
    (∀ (Q : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ),
      Q.det = -1 → Q * Q = s • 1 → 0 < s) ∧
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 →
      ∀ (d : Matrix.GeneralLinearGroup (Fin 2) K) (b lam_sqrt : K)
        (Q : Matrix (Fin 2) (Fin 2) K), lam_sqrt ≠ 0 →
        (b • Q).trace =
          (2 : K)⁻¹ * b * lam_sqrt *
            (kronecker2 d.inv (1 : Matrix (Fin 2) (Fin 2) K) *
              kronecker2 (lam_sqrt⁻¹ • d.1) Q).trace) ∧
    (∀ (d : ℕ), 0 < d → ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
      (∀ i j, IsImagQuadElem d (A i j)) → A.det ≠ 0 → A ^ 5 = c • 1 →
      ∃ μ : ℂ, A = μ • 1) ∧
    (∀ (B : Matrix (Fin 3) (Fin 3) ℚ), B ^ 5 = 1 → B = 1) ∧
    (∀ (R : Type*) [CommRing R] (α β u v : R),
      ext2Multiset [α * u, α * v, β * u, β * v] =
        (sym2Multiset [u, v]).map ((α * β) * ·) +
        (sym2Multiset [α, β]).map ((u * v) * ·)) ∧
    (∀ (K : Type*) [Field K] (a b : K), a ≠ 0 → b ≠ 0 →
      ext2Multiset [a * b, a * b⁻¹, a⁻¹ * b, a⁻¹ * b⁻¹, 1] =
        sym2Multiset [a, b, a⁻¹, b⁻¹]) ∧
    (∀ (K : Type*) [Field K] (w₁ w₂ w₃ w₄ w₅ : K), w₁ ≠ 0 → w₂ ≠ 0 →
      (1 : K) ∈ (ext2Multiset [w₁, w₂, w₃, w₄, w₅]).map ((w₁ * w₂)⁻¹ * ·)) :=
  ⟨fun _ _ _ A₁ A₂ c => sl2_pair_eigenvalue_avoidance A₁ A₂ c,
   rosati_orthogonal_norm,
   real_det_neg_one_sq_pos,
   fun _ _ h2 d b lam_sqrt Q hlam => quaternionic_trace_recovery h2 d b lam_sqrt Q hlam,
   no_order_five_pgl2_imag_quad,
   no_order_five_gl3_rat,
   fun _ _ α β u v => ext2_tensor_identity α β u v,
   fun _ _ a b ha hb => sp4_so5_ext2_sym2_identity a b ha hb,
   fun _ _ w₁ w₂ w₃ w₄ w₅ h1 h2 => rank2_rank3_split_produces_one w₁ w₂ w₃ w₄ w₅ h1 h2⟩

end AbSurfStrongTate
