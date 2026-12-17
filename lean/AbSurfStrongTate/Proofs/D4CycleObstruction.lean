-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proofs for Section 5.5 (`D4CycleObstruction`)

Unconditional proof of the sharp `D₄` Cycle Lemma algebraic core and closed-form `b_N = 3`
obstruction:
1. Scalar commutant and full `M₂(ℚ)` span of the signed-permutation dihedral group `D₄`.
2. Full 4-dimensional joint Hodge cocharacter space for any `b_N ≤ 2` pair (both same-field
   inequivalent types and opposite reflection classes).
3. Exact dimension `4 < 6` for the `b_N = 3` triple `(v₁, v₂, v₃)`.
4. Equivalence of the full `D₄`-orbit Hodge test with `w₁ = w₂ = -w₃ / 2`.
5. Exact closed-form generating polynomials `Lefschetz = (1 + X²)⁶` and
   `Hodge = (1 + X²)⁶ + 4 X⁴ (1 + X²)²`, giving `19/28/19` vs `15/20/15` in degrees `4, 6, 8`.
-/

public section

open scoped BigOperators Matrix

namespace AbSurfStrongTate

private lemma d4Rot_mem : d4RotGL ∈ d4Group :=
  Subgroup.subset_closure (by simp)

private lemma d4Refl_mem : d4ReflGL ∈ d4Group :=
  Subgroup.subset_closure (by simp)

private lemma d4One_mem : (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) ∈ d4Group :=
  d4Group.one_mem

private lemma d4RotRefl_mem : d4RotGL * d4ReflGL ∈ d4Group :=
  d4Group.mul_mem d4Rot_mem d4Refl_mem

theorem d4_scalar_commutant (A : Matrix (Fin 2) (Fin 2) ℚ)
    (hcomm : ∀ g ∈ d4Group, A * g.1 = g.1 * A) : ∃ c : ℚ, A = c • 1 := by
  have hs := hcomm d4ReflGL d4Refl_mem
  have hr := hcomm d4RotGL d4Rot_mem
  have h01 := congr_fun (congr_fun hs 0) 1
  have h10 := congr_fun (congr_fun hs 1) 0
  have hr01 := congr_fun (congr_fun hr 0) 1
  simp only [d4ReflGL, d4RotGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h10 hr01
  have hb : A 0 1 = 0 := by linarith
  have hc : A 1 0 = 0 := by linarith
  have had : A 0 0 = A 1 1 := by linarith
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb, hc, had]

theorem d4_span_eq_top :
    Submodule.span ℚ ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
      (d4Group : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ))) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈
      Submodule.span ℚ ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
        (d4Group : Set _)) :=
    Submodule.subset_span ⟨1, d4One_mem, rfl⟩
  have hS : d4ReflGL.1 ∈
      Submodule.span ℚ ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
        (d4Group : Set _)) :=
    Submodule.subset_span ⟨d4ReflGL, d4Refl_mem, rfl⟩
  have hR : d4RotGL.1 ∈
      Submodule.span ℚ ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
        (d4Group : Set _)) :=
    Submodule.subset_span ⟨d4RotGL, d4Rot_mem, rfl⟩
  have hRS : (d4RotGL * d4ReflGL).1 ∈
      Submodule.span ℚ ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
        (d4Group : Set _)) :=
    Submodule.subset_span ⟨d4RotGL * d4ReflGL, d4RotRefl_mem, rfl⟩
  have hdecomp : A =
      ((A 0 0 + A 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℚ) +
      ((A 0 0 - A 1 1) / 2) • d4ReflGL.1 +
      ((A 1 0 - A 0 1) / 2) • d4RotGL.1 +
      ((A 1 0 + A 0 1) / 2) • (d4RotGL * d4ReflGL).1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d4ReflGL, d4RotGL] <;> ring
  rw [hdecomp]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ hI) (Submodule.smul_mem _ _ hS))
    (Submodule.smul_mem _ _ hR)) (Submodule.smul_mem _ _ hRS)

private def evalPairMap (u v : Fin 2 → ℚ) :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ((Fin 2 → ℚ) × (Fin 2 → ℚ)) where
  toFun A := (A.mulVec u, A.mulVec v)
  map_add' A B := by
    ext i <;> simp [Matrix.add_mulVec]
  map_smul' c A := by
    ext i <;> simp [Matrix.smul_mulVec]

private lemma d4_pair_span_eq_range (u v : Fin 2 → ℚ) :
    Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec u, g.1.mulVec v) } =
    LinearMap.range (evalPairMap u v) := by
  have hset : { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec u, g.1.mulVec v) } =
      (evalPairMap u v) '' ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
        (d4Group : Set _)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, evalPairMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.1, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨M, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
  rw [hset, ← Submodule.map_span, d4_span_eq_top, Submodule.map_top]

theorem d4_pair_same_field_span_top :
    Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v2) } = ⊤ := by
  rw [d4_pair_span_eq_range, LinearMap.range_eq_top]
  intro ⟨x, y⟩
  refine ⟨!![(x 0 + y 0) / 2, (x 0 - y 0) / 2; (x 1 + y 1) / 2, (x 1 - y 1) / 2], ?_⟩
  ext i <;> fin_cases i <;>
    simp [evalPairMap, d4_v1, d4_v2] <;> ring

theorem d4_pair_opp_class_span_top :
    Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v3) } = ⊤ := by
  rw [d4_pair_span_eq_range, LinearMap.range_eq_top]
  intro ⟨x, y⟩
  refine ⟨!![y 0, x 0 - y 0; y 1, x 1 - y 1], ?_⟩
  ext i <;> fin_cases i <;>
    simp [evalPairMap, d4_v1, d4_v3]

private def evalTripleMap :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ((Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ)) where
  toFun A := (A.mulVec d4_v1, A.mulVec d4_v2, A.mulVec d4_v3)
  map_add' A B := by
    ext i <;> simp [Matrix.add_mulVec]
  map_smul' c A := by
    ext i <;> simp [Matrix.smul_mulVec]

theorem d4_triple_span_finrank_four :
    Module.finrank ℚ (Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v2, g.1.mulVec d4_v3) }) = 4 := by
  have hset : { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v2, g.1.mulVec d4_v3) } =
      evalTripleMap '' ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
        (d4Group : Set _)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, evalTripleMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.1, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨M, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
  rw [hset, ← Submodule.map_span, d4_span_eq_top, Submodule.map_top]
  have hinj : Function.Injective evalTripleMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro A hA
    rw [LinearMap.mem_ker] at hA
    have h1 := congr_arg Prod.fst hA
    have h2 := congr_arg (fun p => p.2.1) hA
    have h10 := congr_fun h1 0
    have h11 := congr_fun h1 1
    have h20 := congr_fun h2 0
    have h21 := congr_fun h2 1
    simp only [evalTripleMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, d4_v1, d4_v2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_one, mul_neg] at h10 h11 h20 h21
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self]

/-! ### Exact `b_N = 3` Orbit Criterion and Closed-Form Polynomials -/

theorem hodge_mono_iff_closed (m : TripleMonomial) :
    isHodgeMono m ↔
      axisWeight m.1 = axisWeight m.2.1 ∧
      2 * (axisWeight m.1).1 + (diagWeight m.2.2).1 = 0 ∧
      2 * (axisWeight m.1).2 + (diagWeight m.2.2).2 = 0 := by
  constructor
  · intro h
    have h1 := h false false false
    have h2 := h false false true
    have h3 := h true false false
    have h4 := h true true false
    simp only [d4ActInt, boolSign, intDot, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
    refine ⟨Prod.ext (by omega) (by omega), by omega, by omega⟩
  · rintro ⟨heq, h1, h2⟩ swap sx sy
    rw [← heq]
    cases swap <;> cases sx <;> cases sy <;>
      simp [d4ActInt, boolSign, intDot] <;> omega

/-- Weight-conditioned counts on a single 16-element factor `WeightSelection`. -/
private def axisWeightCount (w : ℤ × ℤ) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun s : WeightSelection => axisWeight s = w ∧ selDegree s = d).card

private def diagWeightCount (w : ℤ × ℤ) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun s : WeightSelection => diagWeight s = w ∧ selDegree s = d).card

private lemma card_triple_given_weights (w₁ w₂ w₃ : ℤ × ℤ) (d : ℕ) :
    (Finset.univ.filter fun m : TripleMonomial =>
      axisWeight m.1 = w₁ ∧ axisWeight m.2.1 = w₂ ∧ diagWeight m.2.2 = w₃ ∧
      monoDegree m = d).card =
    ∑ d₁ ∈ Finset.range 5, ∑ d₂ ∈ Finset.range 5,
      if d₁ + d₂ ≤ d then
        axisWeightCount w₁ d₁ * axisWeightCount w₂ d₂ * diagWeightCount w₃ (d - d₁ - d₂)
      else 0 := by
  have hdeg_le : ∀ s : WeightSelection, selDegree s < 5 := by
    intro ⟨⟨a, b⟩, ⟨c, e⟩⟩
    cases a <;> cases b <;> cases c <;> cases e <;> decide
  let S := Finset.univ.filter fun m : TripleMonomial =>
    axisWeight m.1 = w₁ ∧ axisWeight m.2.1 = w₂ ∧ diagWeight m.2.2 = w₃ ∧ monoDegree m = d
  let fiber (d₁ d₂ : ℕ) := S.filter fun m => selDegree m.1 = d₁ ∧ selDegree m.2.1 = d₂
  have hpart : S.card = ∑ d₁ ∈ Finset.range 5, ∑ d₂ ∈ Finset.range 5, (fiber d₁ d₂).card := by
    have h1 : S.card = ∑ d₁ ∈ Finset.range 5, (S.filter fun m => selDegree m.1 = d₁).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext m
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hm => ⟨selDegree m.1, hdeg_le m.1, hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m hma hmb
        rw [Finset.mem_filter] at hma hmb
        exact hab (hma.2.symm.trans hmb.2)
    rw [h1]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.card_biUnion]
    · congr 1
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
      constructor
      · intro ⟨hm, hd1⟩
        exact ⟨selDegree m.2.1, hdeg_le m.2.1, hm, hd1, rfl⟩
      · rintro ⟨_, _, hm, hd1, _⟩
        exact ⟨hm, hd1⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hma hmb
      rw [Finset.mem_filter] at hma hmb
      exact hab (hma.2.2.symm.trans hmb.2.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
  split_ifs with hle
  · let A₁ := Finset.univ.filter fun s : WeightSelection => axisWeight s = w₁ ∧ selDegree s = d₁
    let A₂ := Finset.univ.filter fun s : WeightSelection => axisWeight s = w₂ ∧ selDegree s = d₂
    let A₃ := Finset.univ.filter fun s : WeightSelection =>
      diagWeight s = w₃ ∧ selDegree s = d - d₁ - d₂
    have heq : fiber d₁ d₂ = A₁ ×ˢ (A₂ ×ˢ A₃) := by
      apply Finset.ext
      intro m
      dsimp only [fiber, S, A₁, A₂, A₃]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, monoDegree]
      constructor
      · rintro ⟨⟨hw1, hw2, hw3, hdeg⟩, hd1, hd2⟩
        exact ⟨⟨hw1, hd1⟩, ⟨hw2, hd2⟩, ⟨hw3, by omega⟩⟩
      · rintro ⟨⟨hw1, hd1⟩, ⟨hw2, hd2⟩, ⟨hw3, hd3⟩⟩
        exact ⟨⟨hw1, hw2, hw3, by omega⟩, hd1, hd2⟩
    rw [heq, Finset.card_product, Finset.card_product]
    unfold axisWeightCount diagWeightCount
    ring
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro m hm
    dsimp only [fiber, S] at hm
    rw [Finset.mem_filter, Finset.mem_filter] at hm
    simp only [monoDegree] at hm
    have := hm.1.2.2.2.2
    have := hm.2.1
    have := hm.2.2
    omega

private lemma pairNet_bounds (p : Bool × Bool) : -1 ≤ pairNet p ∧ pairNet p ≤ 1 := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

private lemma hodge_weight_cases (m : TripleMonomial) (hm : isHodgeMono m) :
    axisWeight m.1 ∈ ({(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
  have ⟨_, h1, h2⟩ := (hodge_mono_iff_closed m).mp hm
  have hb1 := pairNet_bounds m.1.1
  have hb2 := pairNet_bounds m.1.2
  have hb3 := pairNet_bounds m.2.2.1
  have hb4 := pairNet_bounds m.2.2.2
  simp only [axisWeight, diagWeight] at h1 h2 ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma monoCount_lefschetz_eq (d : ℕ) :
    monoCount isLefschetzMono d =
    ∑ d₁ ∈ Finset.range 5, ∑ d₂ ∈ Finset.range 5,
      if d₁ + d₂ ≤ d then
        axisWeightCount (0, 0) d₁ * axisWeightCount (0, 0) d₂ * diagWeightCount (0, 0) (d - d₁ - d₂)
      else 0 := by
  rw [← card_triple_given_weights (0, 0) (0, 0) (0, 0) d]
  unfold monoCount isLefschetzMono
  congr 1
  ext m
  simp [and_assoc]

private lemma monoCount_hodge_eq (d : ℕ) :
    monoCount isHodgeMono d =
    ∑ w ∈ ({(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)),
      ∑ d₁ ∈ Finset.range 5, ∑ d₂ ∈ Finset.range 5,
        if d₁ + d₂ ≤ d then
          axisWeightCount w d₁ * axisWeightCount w d₂ *
            diagWeightCount (-2 * w.1, -2 * w.2) (d - d₁ - d₂)
        else 0 := by
  let W : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
  have hpart :
      monoCount isHodgeMono d =
      ∑ w ∈ W, (Finset.univ.filter fun m : TripleMonomial =>
        axisWeight m.1 = w ∧ axisWeight m.2.1 = w ∧
        diagWeight m.2.2 = (-2 * w.1, -2 * w.2) ∧ monoDegree m = d).card := by
    unfold monoCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hm, hd⟩
        refine ⟨axisWeight m.1, hodge_weight_cases m hm, rfl, ?_, ?_, hd⟩
        · exact ((hodge_mono_iff_closed m).mp hm).1.symm
        · have hcl := (hodge_mono_iff_closed m).mp hm
          exact Prod.ext (by omega) (by omega)
      · rintro ⟨w, _, hw1, hw2, hw3, hd⟩
        refine ⟨(hodge_mono_iff_closed m).mpr ?_, hd⟩
        refine ⟨hw1.trans hw2.symm, ?_, ?_⟩
        · rw [hw1, hw3]; ring
        · rw [hw1, hw3]; ring
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
  rw [hpart]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact card_triple_given_weights w w (-2 * w.1, -2 * w.2) d

private lemma lefschetz_values :
    ∀ k ∈ Finset.range 13,
      monoCount isLefschetzMono k = [1, 0, 6, 0, 15, 0, 20, 0, 15, 0, 6, 0, 1].getD k 0 := by
  intro k hk
  rw [monoCount_lefschetz_eq]
  fin_cases hk <;> decide

private lemma hodge_values :
    ∀ k ∈ Finset.range 13,
      monoCount isHodgeMono k = [1, 0, 6, 0, 19, 0, 28, 0, 19, 0, 6, 0, 1].getD k 0 := by
  intro k hk
  rw [monoCount_hodge_eq]
  fin_cases hk <;> decide

theorem lefschetz_poly_closed_form :
    degreePoly (monoCount isLefschetzMono) = (1 + Polynomial.X ^ 2) ^ 6 := by
  unfold degreePoly
  rw [Finset.sum_congr rfl fun k hk => by rw [lefschetz_values k hk]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    map_zero, map_one, map_ofNat, zero_mul, add_zero, zero_add]
  ring

theorem hodge_poly_closed_form :
    degreePoly (monoCount isHodgeMono) =
      (1 + Polynomial.X ^ 2) ^ 6 + 4 * Polynomial.X ^ 4 * (1 + Polynomial.X ^ 2) ^ 2 := by
  unfold degreePoly
  rw [Finset.sum_congr rfl fun k hk => by rw [hodge_values k hk]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    map_zero, map_one, map_ofNat, zero_mul, add_zero, zero_add]
  ring

theorem sec_5_5_d4_cycle_lemma_and_sharp_obstruction_proved :
    (∀ A : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ g ∈ d4Group, A * g.1 = g.1 * A) → ∃ c : ℚ, A = c • 1) ∧
    (Submodule.span ℚ ((fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.1) ''
      (d4Group : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ))) = ⊤) ∧
    (Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v2) } = ⊤) ∧
    (Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v3) } = ⊤) ∧
    (Module.finrank ℚ (Submodule.span ℚ { p : (Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ) |
      ∃ g ∈ d4Group, p = (g.1.mulVec d4_v1, g.1.mulVec d4_v2, g.1.mulVec d4_v3) }) = 4) ∧
    (∀ m : TripleMonomial,
      isHodgeMono m ↔
        axisWeight m.1 = axisWeight m.2.1 ∧
        2 * (axisWeight m.1).1 + (diagWeight m.2.2).1 = 0 ∧
        2 * (axisWeight m.1).2 + (diagWeight m.2.2).2 = 0) ∧
    (degreePoly (monoCount isLefschetzMono) = (1 + Polynomial.X ^ 2) ^ 6) ∧
    (degreePoly (monoCount isHodgeMono) =
      (1 + Polynomial.X ^ 2) ^ 6 + 4 * Polynomial.X ^ 4 * (1 + Polynomial.X ^ 2) ^ 2) ∧
    (monoCount isHodgeMono 4 = 19 ∧ monoCount isLefschetzMono 4 = 15 ∧
      monoCount isHodgeMono 6 = 28 ∧ monoCount isLefschetzMono 6 = 20 ∧
      monoCount isHodgeMono 8 = 19 ∧ monoCount isLefschetzMono 8 = 15) :=
  ⟨d4_scalar_commutant,
   d4_span_eq_top,
   d4_pair_same_field_span_top,
   d4_pair_opp_class_span_top,
   d4_triple_span_finrank_four,
   hodge_mono_iff_closed,
   lefschetz_poly_closed_form,
   hodge_poly_closed_form,
   ⟨hodge_values 4 (by decide), lefschetz_values 4 (by decide),
    hodge_values 6 (by decide), lefschetz_values 6 (by decide),
    hodge_values 8 (by decide), lefschetz_values 8 (by decide)⟩⟩

end AbSurfStrongTate
