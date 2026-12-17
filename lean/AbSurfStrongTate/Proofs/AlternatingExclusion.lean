-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proofs for Section 6.2 (`AlternatingExclusion`)

Unconditional proofs of:
1. Closure of `¬ HasSection · S` (for simple non-abelian `S`) under subgroups, quotients,
   extensions, finite products, and solvable groups.
2. Disjoint `r`-cycles inside `alternatingGroup (Fin n)` for odd prime `r` and `r * (d + 1) ≤ n`.
3. Elementary abelian `r`-rank bound `≤ d` for finite `r`-subgroups of `GL_d(F)` (`r > d`,
   `(r : F) ≠ 0`), via the second-center determinant argument over `AlgebraicClosure F`.
4. Exact `p`-group cardinality of the congruence kernel `ker(GL_d(ℤ/p^{k+1}ℤ) → GL_d(ℤ/pℤ))`.
5. Uniform alternating-section exclusion threshold `n₀ ≥ 5` for `GL_d(ℤ/p^{k+1}ℤ)` and groups
   of order `≤ m`.
-/

public section

open scoped BigOperators Matrix

namespace AbSurfStrongTate

/-! ### Part 1: Closure of Simple Non-Abelian Section Exclusion -/

private lemma hasSection_subgroup {G S : Type*} [Group G] [Group S]
    (H : Subgroup G) (h : HasSection H S) : HasSection G S := by
  rcases h with ⟨K, f, hf⟩
  let φ : K.map H.subtype →* K :=
    { toFun := fun x =>
        ⟨⟨x.1, by
          rcases Subgroup.mem_map.mp x.2 with ⟨y, _, hy⟩
          rw [← hy]; exact y.2⟩, by
          rcases Subgroup.mem_map.mp x.2 with ⟨y, hyK, hy⟩
          have hy' : y = ⟨x.1, by rw [← hy]; exact y.2⟩ := Subtype.ext hy
          simpa [← hy'] using hyK⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; rfl
      map_mul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl }
  refine ⟨K.map H.subtype, f.comp φ, fun s => ?_⟩
  obtain ⟨y, rfl⟩ := hf s
  refine ⟨⟨y.1.1, Subgroup.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩, ?_⟩
  change f (φ ⟨y.1.1, _⟩) = f y
  congr 1

private lemma hasSection_of_surj {G Q S : Type*} [Group G] [Group Q] [Group S]
    (f : G →* Q) (hf : Function.Surjective f) (h : HasSection Q S) : HasSection G S := by
  rcases h with ⟨H, g, hg⟩
  let ψ : H.comap f →* H :=
    { toFun := fun x => ⟨f x.1, x.2⟩
      map_one' := by apply Subtype.ext; exact map_one f
      map_mul' := fun x y => by apply Subtype.ext; exact map_mul f x.1 y.1 }
  refine ⟨H.comap f, g.comp ψ, fun s => ?_⟩
  obtain ⟨⟨q, hq⟩, rfl⟩ := hg s
  obtain ⟨x, rfl⟩ := hf q
  exact ⟨⟨x, hq⟩, rfl⟩

private lemma hasSection_extension {G S : Type*} [Group G] [Group S]
    (hS : IsSimpleGroup S) (N : Subgroup G) [N.Normal]
    (hN : ¬ HasSection N S) (hQ : ¬ HasSection (G ⧸ N) S) : ¬ HasSection G S := by
  rintro ⟨H, f, hf⟩
  let K : Subgroup H := N.subgroupOf H
  have hKnorm : K.Normal := Subgroup.normal_subgroupOf
  let imK : Subgroup S := K.map f
  have _ : imK.Normal := hKnorm.map f hf
  rcases hS.eq_bot_or_eq_top_of_normal imK with hbot | htop
  · have hle : K ≤ f.ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      have : f x ∈ imK := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hbot] at this
      exact this
    let M : Subgroup (G ⧸ N) := H.map (QuotientGroup.mk' N)
    let qf : H ⧸ K →* S := QuotientGroup.lift K f hle
    have hqf_surj : Function.Surjective qf := by
      intro s
      obtain ⟨x, rfl⟩ := hf s
      exact ⟨QuotientGroup.mk x, rfl⟩
    let φ : H →* M := (QuotientGroup.mk' N).subgroupMap H
    have hφ_surj : Function.Surjective φ := by
      intro ⟨y, hy⟩
      rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hφ_ker : φ.ker = K := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, φ, Subtype.ext_iff, Subgroup.coe_one, K,
        Subgroup.mem_subgroupOf]
      change QuotientGroup.mk' N x = 1 ↔ x ∈ N
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    let e : H ⧸ K ≃* M :=
      (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
    exact hQ ⟨M, qf.comp e.symm.toMonoidHom, hqf_surj.comp e.symm.surjective⟩
  · let L : Subgroup N := H.subgroupOf N
    let g : L →* S :=
      { toFun := fun y => f ⟨y.1.1, y.2⟩
        map_one' := by exact map_one f
        map_mul' := fun x y => by exact map_mul f ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ }
    have hg_surj : Function.Surjective g := by
      intro s
      have hs : s ∈ imK := by rw [htop]; trivial
      rcases Subgroup.mem_map.mp hs with ⟨⟨x, hxH⟩, hxN, rfl⟩
      exact ⟨⟨⟨x, hxN⟩, hxH⟩, rfl⟩
    exact hN ⟨L, g, hg_surj⟩

private lemma not_hasSection_subsingleton {G S : Type*} [Group G] [Group S]
    [Subsingleton G] (hnonab : ¬ ∀ a b : S, a * b = b * a) : ¬ HasSection G S := by
  rintro ⟨H, f, hf⟩
  apply hnonab
  intro a b
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  have hxy : x = y := Subtype.ext (Subsingleton.elim x.1 y.1)
  rw [hxy]

private lemma hasSection_pi {S : Type*} [Group S]
    (hS : IsSimpleGroup S) (hnonab : ¬ ∀ a b : S, a * b = b * a) :
    ∀ (m : ℕ) (G : Fin m → Type*) [∀ i, Group (G i)],
      (∀ i, ¬ HasSection (G i) S) → ¬ HasSection (∀ i, G i) S
  | 0, G, _, _ => not_hasSection_subsingleton hnonab
  | m + 1, G, _, hG => by
    let proj : (∀ i : Fin (m + 1), G i) →* (∀ j : Fin m, G j.succ) :=
      { toFun := fun f j => f j.succ
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hproj_surj : Function.Surjective proj := by
      intro f
      refine ⟨Fin.cases 1 f, ?_⟩
      funext j; simp [proj]
    have hker : ¬ HasSection proj.ker S := by
      let e0 : proj.ker →* G 0 :=
        { toFun := fun x => x.1 0
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have he0_inj : Function.Injective e0 := by
        intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        apply Subtype.ext; funext i
        refine Fin.cases hxy ?_ i
        intro j
        have hx' := congr_fun hx j
        have hy' := congr_fun hy j
        exact hx'.trans hy'.symm
      intro hsec
      rcases hsec with ⟨H, f, hf⟩
      let M' : Subgroup (G 0) := H.map e0
      let inv : M' →* H :=
        { toFun := fun z =>
            ⟨Classical.choose (Subgroup.mem_map.mp z.2),
             (Classical.choose_spec (Subgroup.mem_map.mp z.2)).1⟩
          map_one' := by
            apply Subtype.ext; apply he0_inj
            have := (Classical.choose_spec (Subgroup.mem_map.mp (1 : M').2)).2
            simpa using this
          map_mul' := fun a b => by
            apply Subtype.ext; apply he0_inj
            have ha := (Classical.choose_spec (Subgroup.mem_map.mp a.2)).2
            have hb := (Classical.choose_spec (Subgroup.mem_map.mp b.2)).2
            have hab := (Classical.choose_spec (Subgroup.mem_map.mp (a * b).2)).2
            change e0 (Classical.choose _) = e0 (Classical.choose _ * Classical.choose _)
            rw [map_mul, ha, hb, hab]; rfl }
      have hsurj : Function.Surjective (f.comp inv) := by
        intro s
        obtain ⟨x, rfl⟩ := hf s
        refine ⟨⟨e0 x.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩, ?_⟩
        change f (inv ⟨e0 x.1, _⟩) = f x
        congr 1; apply Subtype.ext; apply he0_inj
        exact (Classical.choose_spec (Subgroup.mem_map.mp
          (Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩ : e0 x.1 ∈ M'))).2
      exact hG 0 ⟨M', f.comp inv, hsurj⟩
    have hquot : ¬ HasSection ((∀ i : Fin (m + 1), G i) ⧸ proj.ker) S := by
      let e := QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj
      intro hsec
      exact hasSection_pi hS hnonab m (fun j => G j.succ) (fun j => hG j.succ)
        (hasSection_of_surj e.symm.toMonoidHom e.symm.surjective hsec)
    exact hasSection_extension hS proj.ker hker hquot

private lemma not_hasSection_solvable {G S : Type*} [Group G] [Group S]
    (hS : IsSimpleGroup S) (hnonab : ¬ ∀ a b : S, a * b = b * a)
    (hsolv : Group.IsSolvable G) : ¬ HasSection G S := by
  rintro ⟨H, f, hf⟩
  have hS_solv : Group.IsSolvable S := Group.isSolvable_of_surjective hf
  have hcomm_ne_bot : commutator S ≠ ⊥ := by
    intro hbot
    apply hnonab
    intro a b
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator S :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hbot, Subgroup.mem_bot] at hmem
    have h1 : a * b * a⁻¹ = b := eq_of_mul_inv_eq_one hmem
    calc a * b = a * b * a⁻¹ * a := by group
      _ = b * a := by rw [h1]
  have hcomm_top : commutator S = ⊤ :=
    (hS.eq_bot_or_eq_top_of_normal (commutator S)).resolve_left hcomm_ne_bot
  have hder : ∀ k : ℕ, derivedSeries S k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [derivedSeries_succ, ih]
      exact hcomm_top
  obtain ⟨k, hk⟩ := hS_solv.solvable
  rw [hder k] at hk
  apply hnonab
  intro a b
  have ha : a ∈ (⊥ : Subgroup S) := hk ▸ Subgroup.mem_top a
  have hb : b ∈ (⊥ : Subgroup S) := hk ▸ Subgroup.mem_top b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

/-! ### Part 2: Disjoint `r`-Cycles in `A_n` -/

private def blockCycleFun (r d n : ℕ) (hr : 0 < r) (hle : r * (d + 1) ≤ n)
    (i : Fin (d + 1)) (k : Fin n) : Fin n :=
  if _h : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r then
    ⟨i.val * r + (k.val - i.val * r + 1) % r, by
      have hm : (k.val - i.val * r + 1) % r < r := Nat.mod_lt _ hr
      have h1 : (i.val + 1) * r ≤ r * (d + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left r i.isLt
      have h2 : i.val * r + r = (i.val + 1) * r := by ring
      omega⟩
  else k

private def blockCycleInv (r d n : ℕ) (hr : 0 < r) (hle : r * (d + 1) ≤ n)
    (i : Fin (d + 1)) (k : Fin n) : Fin n :=
  if h : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r then
    ⟨i.val * r + (k.val - i.val * r + (r - 1)) % r, by
      have hm : (k.val - i.val * r + (r - 1)) % r < r := Nat.mod_lt _ hr
      have h1 : (i.val + 1) * r ≤ r * (d + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left r i.isLt
      have h2 : i.val * r + r = (i.val + 1) * r := by ring
      omega⟩
  else k

private def blockCycle (r d n : ℕ) (hr : 0 < r) (hle : r * (d + 1) ≤ n)
    (i : Fin (d + 1)) : Equiv.Perm (Fin n) where
  toFun := blockCycleFun r d n hr hle i
  invFun := blockCycleInv r d n hr hle i
  left_inv k := by
    unfold blockCycleFun blockCycleInv
    by_cases h : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
    · have hm : (k.val - i.val * r + 1) % r < r := Nat.mod_lt _ hr
      have h2 : i.val * r + r = (i.val + 1) * r := by ring
      have h' : i.val * r ≤ i.val * r + (k.val - i.val * r + 1) % r ∧
          i.val * r + (k.val - i.val * r + 1) % r < (i.val + 1) * r := by omega
      rw [dite_eq_left h, dite_eq_left h']
      apply Fin.ext
      simp only [Nat.add_sub_cancel_left]
      have hmod : ((k.val - i.val * r + 1) % r + (r - 1)) % r = (k.val - i.val * r) % r := by
        rw [Nat.mod_add_mod, show k.val - i.val * r + 1 + (r - 1) = (k.val - i.val * r) + r by omega,
          Nat.add_mod_right]
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [dite_eq_right h, dite_eq_right h]
  right_inv k := by
    unfold blockCycleFun blockCycleInv
    by_cases h : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
    · have hm : (k.val - i.val * r + (r - 1)) % r < r := Nat.mod_lt _ hr
      have h2 : i.val * r + r = (i.val + 1) * r := by ring
      have h' : i.val * r ≤ i.val * r + (k.val - i.val * r + (r - 1)) % r ∧
          i.val * r + (k.val - i.val * r + (r - 1)) % r < (i.val + 1) * r := by omega
      rw [dite_eq_left h, dite_eq_left h']
      apply Fin.ext
      simp only [Nat.add_sub_cancel_left]
      have hmod : ((k.val - i.val * r + (r - 1)) % r + 1) % r = (k.val - i.val * r) % r := by
        rw [Nat.mod_add_mod, show k.val - i.val * r + (r - 1) + 1 = (k.val - i.val * r) + r by omega,
          Nat.add_mod_right]
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [dite_eq_right h, dite_eq_right h]

private lemma blockCycle_pow_apply (r d n : ℕ) (hr : 0 < r) (hle : r * (d + 1) ≤ n)
    (i : Fin (d + 1)) (m : ℕ) (k : Fin n) :
    ((blockCycle r d n hr hle i) ^ m) k =
      if _h : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r then
        ⟨i.val * r + (k.val - i.val * r + m) % r, by
          have hm : (k.val - i.val * r + m) % r < r := Nat.mod_lt _ hr
          have h1 : (i.val + 1) * r ≤ r * (d + 1) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left r i.isLt
          have h2 : i.val * r + r = (i.val + 1) * r := by ring
          omega⟩
      else k := by
  induction m with
  | zero =>
    by_cases h : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
    · have h2 : i.val * r + r = (i.val + 1) * r := by ring
      rw [pow_zero, Equiv.Perm.one_apply, dite_eq_left h]
      apply Fin.ext
      simp only [add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [pow_zero, Equiv.Perm.one_apply, dite_eq_right h]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    by_cases h : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
    · have hm : (k.val - i.val * r + m) % r < r := Nat.mod_lt _ hr
      have h2 : i.val * r + r = (i.val + 1) * r := by ring
      have h' : i.val * r ≤ i.val * r + (k.val - i.val * r + m) % r ∧
          i.val * r + (k.val - i.val * r + m) % r < (i.val + 1) * r := by omega
      rw [dite_eq_left h, dite_eq_left h]
      change blockCycleFun r d n hr hle i _ = _
      unfold blockCycleFun
      rw [dite_eq_left h']
      apply Fin.ext
      simp only [Nat.add_sub_cancel_left]
      rw [Nat.mod_add_mod, add_assoc]
    · rw [dite_eq_right h, dite_eq_right h]
      change blockCycleFun r d n hr hle i k = k
      unfold blockCycleFun
      rw [dite_eq_right h]

private lemma blockCycle_pow_r (r d n : ℕ) (hr : 0 < r) (hle : r * (d + 1) ≤ n)
    (i : Fin (d + 1)) : (blockCycle r d n hr hle i) ^ r = 1 := by
  ext k
  rw [blockCycle_pow_apply, Equiv.Perm.one_apply]
  by_cases h : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
  · have h2 : i.val * r + r = (i.val + 1) * r := by ring
    rw [dite_eq_left h]
    simp only [Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [dite_eq_right h]

private lemma blockCycle_disjoint (r d n : ℕ) (hr : 0 < r) (hle : r * (d + 1) ≤ n)
    {i j : Fin (d + 1)} (hij : i ≠ j) :
    Equiv.Perm.Disjoint (blockCycle r d n hr hle i) (blockCycle r d n hr hle j) := by
  intro k
  by_cases hi : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
  · right
    have hj : ¬ (j.val * r ≤ k.val ∧ k.val < (j.val + 1) * r) := by
      rintro ⟨h1, h2⟩
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne this with hlt | hgt
      · have : (i.val + 1) * r ≤ j.val * r := Nat.mul_le_mul_right r hlt
        omega
      · have : (j.val + 1) * r ≤ i.val * r := Nat.mul_le_mul_right r hgt
        omega
    change blockCycleFun r d n hr hle j k = k
    unfold blockCycleFun
    rw [dite_eq_right hj]
  · left
    change blockCycleFun r d n hr hle i k = k
    unfold blockCycleFun
    rw [dite_eq_right hi]

private lemma blockCycle_mem_alternating (r d n : ℕ) (hr : Nat.Prime r) (hr2 : 2 < r)
    (hle : r * (d + 1) ≤ n) (i : Fin (d + 1)) :
    blockCycle r d n hr.pos hle i ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have hpow : (Equiv.Perm.sign (blockCycle r d n hr.pos hle i)) ^ r = 1 := by
    rw [← map_pow, blockCycle_pow_r, map_one]
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (blockCycle r d n hr.pos hle i)) with h1 | hm1
  · exact h1
  · rw [hm1, hodd.neg_one_pow] at hpow
    exact absurd hpow (by decide)

theorem alternating_has_elem_abelian_section (r d n : ℕ)
    (hr : Nat.Prime r) (hr2 : 2 < r) (hle : r * (d + 1) ≤ n) :
    HasSection (alternatingGroup (Fin n)) (Multiplicative (Fin (d + 1) → ZMod r)) := by
  have _ : NeZero r := ⟨hr.ne_zero⟩
  let σ : Fin (d + 1) → alternatingGroup (Fin n) :=
    fun i => ⟨blockCycle r d n hr.pos hle i, blockCycle_mem_alternating r d n hr hr2 hle i⟩
  have hcomm : ∀ i j : Fin (d + 1), Commute (σ i) (σ j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · apply Subtype.ext
      exact (blockCycle_disjoint r d n hr.pos hle hij).commute
  have hpow_r : ∀ i : Fin (d + 1), (σ i) ^ r = 1 := fun i =>
    Subtype.ext (blockCycle_pow_r r d n hr.pos hle i)
  let φ_i (i : Fin (d + 1)) : Multiplicative (ZMod r) →* alternatingGroup (Fin n) :=
    { toFun := fun x => (σ i) ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change (σ i) ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y : ZMod r).val) =
          (σ i) ^ (Multiplicative.toAdd x).val * (σ i) ^ (Multiplicative.toAdd y).val
        rw [← pow_add, ZMod.val_add]
        have hq := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) r
        conv_rhs => rw [← hq, pow_add, pow_mul, hpow_r i, one_pow, one_mul] }
  have hφ_comm : ∀ i j x y, Commute (φ_i i x) (φ_i j y) := fun i j x y =>
    ((hcomm i j).pow_left _).pow_right _
  let φ : Multiplicative (Fin (d + 1) → ZMod r) →* alternatingGroup (Fin n) :=
    { toFun := fun v =>
        Finset.noncommProd Finset.univ
          (fun i => φ_i i (Multiplicative.ofAdd (Multiplicative.toAdd v i)))
          (fun i _ j _ _ => hφ_comm i j _ _)
      map_one' := by
        simp only [toAdd_one, Pi.zero_apply, ofAdd_zero, map_one]
        exact (Finset.noncommProd_eq_pow_card _ _ _ _ (fun _ _ => rfl)).trans (one_pow _)
      map_mul' := fun u v => by
        have h := Finset.noncommProd_mul_distrib (s := Finset.univ)
          (f := fun i => φ_i i (Multiplicative.ofAdd (Multiplicative.toAdd u i)))
          (g := fun i => φ_i i (Multiplicative.ofAdd (Multiplicative.toAdd v i)))
          (fun i _ j _ _ => hφ_comm i j _ _)
          (fun i _ j _ _ => hφ_comm i j _ _)
          (fun i _ j _ _ => hφ_comm i j _ _)
        rw [← h]
        refine Finset.noncommProd_congr rfl (fun i _ => ?_) _
        exact map_mul (φ_i i) _ _ }
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    apply Multiplicative.toAdd.injective
    funext i
    let k0 : Fin n := ⟨i.val * r, by
      have h1 : (i.val + 1) * r ≤ r * (d + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left r i.isLt
      have h2 : i.val * r + r = (i.val + 1) * r := by ring
      have := hr.pos
      omega⟩
    have heval : ∀ w : Multiplicative (Fin (d + 1) → ZMod r),
        ((φ w).1 k0).val = i.val * r + (Multiplicative.toAdd w i).val := by
      intro w
      let f_w : Fin (d + 1) → alternatingGroup (Fin n) :=
        fun j => (σ j) ^ (Multiplicative.toAdd w j).val
      have hf_comm : Set.Pairwise ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))) fun a b => Commute (f_w a) (f_w b) :=
        fun a _ b _ _ => ((hcomm a b).pow_left _).pow_right _
      have hfix : ∀ (S : Finset (Fin (d + 1)))
          (hS : Set.Pairwise (S : Set (Fin (d + 1))) fun a b => Commute (f_w a) (f_w b)),
          i ∉ S → ((Finset.noncommProd S f_w hS).1 k0) = k0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _ _; simp
        | insert a s ha ih =>
          intro hS hni
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Subgroup.coe_mul,
            Equiv.Perm.mul_apply, ih _ (fun hi => hni (Finset.mem_insert_of_mem hi))]
          have hai : a ≠ i := fun h => hni (h ▸ Finset.mem_insert_self a s)
          change ((blockCycle r d n hr.pos hle a) ^ (Multiplicative.toAdd w a).val) k0 = k0
          rw [blockCycle_pow_apply]
          have hnot : ¬ (a.val * r ≤ k0.val ∧ k0.val < (a.val + 1) * r) := by
            rintro ⟨h1, h2⟩
            have hne : a.val ≠ i.val := fun h => hai (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (a.val + 1) * r ≤ i.val * r := Nat.mul_le_mul_right r hlt
              simp only [k0] at h2; omega
            · have : (i.val + 1) * r ≤ a.val * r := Nat.mul_le_mul_right r hgt
              have h2' : i.val * r + r = (i.val + 1) * r := by ring
              have := hr.pos
              simp only [k0] at h1; omega
          rw [dite_eq_right hnot]
      have hsplit : φ w = f_w i * Finset.noncommProd (Finset.univ.erase i) f_w
          (fun a _ b _ _ => ((hcomm a b).pow_left _).pow_right _) := by
        change Finset.noncommProd Finset.univ f_w hf_comm = _
        have hins : Finset.univ = insert i (Finset.univ.erase i) :=
          (Finset.insert_erase (Finset.mem_univ i)).symm
        have hsub := Finset.noncommProd_insert_of_notMem (Finset.univ.erase i) i f_w
          (fun a _ b _ _ => ((hcomm a b).pow_left _).pow_right _) (Finset.notMem_erase i _)
        calc Finset.noncommProd Finset.univ f_w _
            = Finset.noncommProd (insert i (Finset.univ.erase i)) f_w
                (fun a _ b _ _ => ((hcomm a b).pow_left _).pow_right _) :=
              Finset.noncommProd_congr hins (fun _ _ => rfl) _
          _ = _ := hsub
      rw [hsplit, Subgroup.coe_mul, Equiv.Perm.mul_apply]
      have hfix' := hfix (Finset.univ.erase i) (fun a _ b _ _ => ((hcomm a b).pow_left _).pow_right _) (Finset.notMem_erase i _)
      rw [hfix']
      change (((blockCycle r d n hr.pos hle i) ^ (Multiplicative.toAdd w i).val) k0).val = _
      rw [blockCycle_pow_apply]
      have hin : i.val * r ≤ k0.val ∧ k0.val < (i.val + 1) * r := by
        have h2 : i.val * r + r = (i.val + 1) * r := by ring
        have := hr.pos
        simp only [k0]; omega
      rw [dite_eq_left hin]
      simp only [k0, Nat.sub_self, zero_add]
      rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have h1 := heval u
    have h2 := heval v
    rw [huv] at h1
    have hval : (Multiplicative.toAdd u i).val = (Multiplicative.toAdd v i).val := by omega
    exact (ZMod.val_injective r) hval
  let e := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b hab => hφ_inj (congr_arg Subtype.val hab), φ.rangeRestrict_surjective⟩
  exact ⟨φ.range, e.symm.toMonoidHom, e.symm.surjective⟩

/-! ### Part 3: Elementary Abelian `r`-Rank Bound in `GL_d(F)` (`r > d`, `(r : F) ≠ 0`) -/

private lemma sep_pow_sub_one_split {K : Type*} [Field K] {r m : ℕ}
    (hrK : (r : K) ≠ 0) {V : Type*} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (hT : T ^ (r ^ m) = 1) (ζ : K) (hζ : ζ ^ (r ^ m) = 1) :
    IsCompl (LinearMap.ker (T - ζ • (1 : V →ₗ[K] V)))
            (LinearMap.range (T - ζ • (1 : V →ₗ[K] V))) := by
  let N := r ^ m
  have hNne : (N : K) ≠ 0 := by
    simp only [N, Nat.cast_pow]
    exact pow_ne_zero m hrK
  have hζne : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · exact hNne (by simp [hN0])
    · rw [zero_pow hNpos.ne'] at hζ; exact zero_ne_one hζ
  let S : V →ₗ[K] V := T - ζ • (1 : V →ₗ[K] V)
  let Q : V →ₗ[K] V := ∑ k ∈ Finset.range N, (ζ ^ (N - 1 - k)) • (T ^ k)
  have hSQ : S * Q = 0 := by
    have h1 : (T - ζ • (1 : V →ₗ[K] V)) * Q = T ^ N - (ζ ^ N) • (1 : V →ₗ[K] V) := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      have hL : ∑ k ∈ Finset.range N, T * (ζ ^ (N - 1 - k) • T ^ k) =
          ∑ k ∈ Finset.range N, ζ ^ (N - 1 - k) • T ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, ← pow_succ']
      have hR : ∑ k ∈ Finset.range N, (ζ • (1 : V →ₗ[K] V)) * (ζ ^ (N - 1 - k) • T ^ k) =
          ∑ k ∈ Finset.range N, ζ ^ (N - k) • T ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [smul_mul_assoc, one_mul, smul_smul, ← pow_succ', show N - 1 - k + 1 = N - k by omega]
      rw [hL, hR]
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · rw [hN0]; simp
      · obtain ⟨M, hNM⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
        simp only [hNM, Nat.succ_eq_add_one]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, Nat.sub_zero]
        have heq : ∑ k ∈ Finset.range M, ζ ^ (M - k) • T ^ (k + 1) =
            ∑ k ∈ Finset.range M, ζ ^ (M + 1 - (k + 1)) • T ^ (k + 1) :=
          Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_add_right]
        rw [heq]; abel
    change (T - ζ • (1 : V →ₗ[K] V)) * Q = 0
    rw [h1, hT, hζ, one_smul, sub_self]
  have hQ_ker : ∀ v ∈ LinearMap.ker S, Q v = ((N : K) * ζ ^ (N - 1)) • v := by
    intro v hv
    have hTv : T v = ζ • v := sub_eq_zero.mp hv
    have hTpow : ∀ k : ℕ, (T ^ k) v = (ζ ^ k) • v := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTv, smul_smul, ← pow_succ]
    simp only [Q, LinearMap.sum_apply, LinearMap.smul_apply]
    have hterm : ∀ k ∈ Finset.range N,
        ζ ^ (N - 1 - k) • (T ^ k) v = ζ ^ (N - 1) • v := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hTpow k, smul_smul, ← pow_add, show N - 1 - k + k = N - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul K N, smul_smul]
  have hQ_range : ∀ w ∈ LinearMap.range S, Q w = 0 := by
    rintro _ ⟨v, rfl⟩
    have hQS : Q * S = 0 := by
      have hcomm_SQ : Commute S Q := by
        have hcommT : Commute T Q := by
          simp only [Commute, SemiconjBy, Q, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
        have hcomm1 : Commute (ζ • (1 : V →ₗ[K] V)) Q := by
          simp [Commute, SemiconjBy]
        exact hcommT.sub_left hcomm1
      rw [← hcomm_SQ.eq, hSQ]
    have := LinearMap.congr_fun hQS v
    simpa [Module.End.mul_apply] using this
  have hscale_ne : (N : K) * ζ ^ (N - 1) ≠ 0 := mul_ne_zero hNne (pow_ne_zero _ hζne)
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v ⟨hker, hrange⟩
    have h1 := hQ_ker v hker
    have h2 := hQ_range v hrange
    rw [h2] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left hscale_ne
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    let c := ((N : K) * ζ ^ (N - 1))⁻¹
    have hQv_ker : c • Q v ∈ LinearMap.ker S := by
      rw [LinearMap.mem_ker, map_smul]
      have := LinearMap.congr_fun hSQ v
      simp only [Module.End.mul_apply, LinearMap.zero_apply] at this
      rw [this, smul_zero]
    let R : V →ₗ[K] V := ∑ k ∈ Finset.range N, (ζ ^ (N - 1 - k)) •
      (∑ j ∈ Finset.range k, (ζ ^ (k - 1 - j)) • (T ^ j))
    have hSR : Q - ((N : K) * ζ ^ (N - 1)) • (1 : V →ₗ[K] V) = S * R := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range N,
          S * ((ζ ^ (N - 1 - k)) • ∑ j ∈ Finset.range k, (ζ ^ (k - 1 - j)) • (T ^ j)) =
          (ζ ^ (N - 1 - k)) • (T ^ k - (ζ ^ k) • (1 : V →ₗ[K] V)) := by
        intro k _
        rw [mul_smul_comm]
        congr 1
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          simp only [S, Nat.succ_eq_add_one, Nat.add_sub_cancel, sub_mul, Finset.mul_sum,
            Finset.sum_sub_distrib]
          have hL : ∑ j ∈ Finset.range (m' + 1), T * (ζ ^ (m' - j) • T ^ j) =
              ∑ j ∈ Finset.range (m' + 1), ζ ^ (m' - j) • T ^ (j + 1) :=
            Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, ← pow_succ']
          have hR : ∑ j ∈ Finset.range (m' + 1), (ζ • (1 : V →ₗ[K] V)) * (ζ ^ (m' - j) • T ^ j) =
              ∑ j ∈ Finset.range (m' + 1), ζ ^ (m' + 1 - j) • T ^ j :=
            Finset.sum_congr rfl fun j hj => by
              rw [Finset.mem_range] at hj
              rw [smul_mul_assoc, one_mul, smul_smul, ← pow_succ',
                show m' - j + 1 = m' + 1 - j by omega]
          rw [hL, hR, Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [Nat.sub_self, pow_zero, one_smul, Nat.sub_zero]
          have heq : ∑ j ∈ Finset.range m', ζ ^ (m' - j) • T ^ (j + 1) =
              ∑ j ∈ Finset.range m', ζ ^ (m' + 1 - (j + 1)) • T ^ (j + 1) :=
            Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_add_right]
          rw [heq]; abel
      rw [Finset.sum_congr rfl hterm]
      simp only [smul_sub, Finset.sum_sub_distrib]
      congr 1
      have hconst : ∑ k ∈ Finset.range N, ζ ^ (N - 1 - k) • (ζ ^ k • (1 : V →ₗ[K] V)) =
          ∑ k ∈ Finset.range N, ζ ^ (N - 1) • (1 : V →ₗ[K] V) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [smul_smul, ← pow_add, show N - 1 - k + k = N - 1 by omega]
      rw [hconst, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K N, smul_smul]
    have hrem_range : v - c • Q v ∈ LinearMap.range S := by
      refine ⟨-c • R v, ?_⟩
      have h1 := LinearMap.congr_fun hSR v
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        Module.End.mul_apply] at h1
      rw [map_smul, ← h1, smul_sub, smul_smul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add]
      simp only [c, inv_mul_cancel₀ hscale_ne, one_smul]
      abel
    rw [show v = c • Q v + (v - c • Q v) by abel]
    exact Submodule.add_mem_sup hQv_ker hrem_range

private lemma pgroup_embeds_torus_of_lt_prime.{u} {K : Type u} [Field K] [IsAlgClosed K]
    {r : ℕ} (hr : Nat.Prime r) (hrK : (r : K) ≠ 0) :
    ∀ (d : ℕ) {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = d → d < r →
      ∀ (P : Type u) [Group P] [Finite P], IsPGroup r P →
      ∀ (ρ : P →* (V ≃ₗ[K] V)), Function.Injective ρ →
      ∃ φ : P →* (Fin d → Kˣ), Function.Injective φ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hdim hdr P _ _ hP ρ hρ
    let _ : Fintype P := Fintype.ofFinite P
    by_cases hd0 : d = 0
    · subst hd0
      have _ : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨1, fun a b _ => hρ (LinearEquiv.ext fun v => Subsingleton.elim _ _)⟩
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have _ : Nontrivial V := Module.finrank_pos_iff.mp (hdim ▸ hdpos)
      by_cases hAllScalar : ∀ g : P, ∃ c : Kˣ, ∀ v : V, ρ g v = c.1 • v
      · choose c hc using hAllScalar
        let ψ : P →* Kˣ :=
          { toFun := c
            map_one' := by
              obtain ⟨v, hv⟩ := exists_ne (0 : V)
              have h1 := hc 1 v
              rw [map_one] at h1
              change v = (c 1).1 • v at h1
              exact Units.ext ((smul_left_injective K hv) (h1.symm.trans (one_smul K v).symm))
            map_mul' := fun x y => by
              obtain ⟨v, hv⟩ := exists_ne (0 : V)
              have hxy := hc (x * y) v
              rw [map_mul] at hxy
              change (ρ x) ((ρ y) v) = (c (x * y)).1 • v at hxy
              rw [hc y v, map_smul, hc x v, smul_smul, mul_comm (c y).1 (c x).1] at hxy
              exact Units.ext ((smul_left_injective K hv) hxy.symm) }
        let φ : P →* (Fin d → Kˣ) :=
          { toFun := fun g _ => ψ g
            map_one' := by funext _; exact map_one ψ
            map_mul' := fun x y => by funext _; exact map_mul ψ x y }
        refine ⟨φ, fun x y hxy => hρ (LinearEquiv.ext fun v => ?_)⟩
        have h0 := congr_fun hxy ⟨0, hdpos⟩
        change c x = c y at h0
        rw [hc x v, hc y v, h0]
      · push Not at hAllScalar
        by_cases hZScalar : ∀ g ∈ Subgroup.center P, ∃ c : Kˣ, ∀ v : V, ρ g v = c.1 • v
        · by_cases hPab : ∀ x y : P, x * y = y * x
          · rcases hAllScalar with ⟨g, hg⟩
            have hgZ : g ∈ Subgroup.center P := Subgroup.mem_center_iff.mpr fun y => hPab y g
            rcases hZScalar g hgZ with ⟨c, hc⟩
            rcases hg c with ⟨v, hv⟩; exact (hv (hc v)).elim
          · exfalso
            have _ : Fact (Nat.Prime r) := ⟨hr⟩
            have hQ_pg : IsPGroup r (P ⧸ Subgroup.center P) := hP.to_quotient _
            have _ : Nontrivial (P ⧸ Subgroup.center P) := by
              rw [nontrivial_iff]
              push Not at hPab
              rcases hPab with ⟨x, y, hxy⟩
              refine ⟨QuotientGroup.mk x, 1, fun h => hxy ?_⟩
              have hxZ : x ∈ Subgroup.center P := (QuotientGroup.eq_one_iff x).mp h
              exact (Subgroup.mem_center_iff.mp hxZ y).symm
            have _ := hQ_pg.center_nontrivial
            obtain ⟨⟨q, hqZ⟩, hq1'⟩ := exists_ne (1 : Subgroup.center (P ⧸ Subgroup.center P))
            have hq1 : q ≠ 1 := fun h => hq1' (Subtype.ext h)
            obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
            have hx_notZ : x ∉ Subgroup.center P := by
              intro hxZ; exact hq1 ((QuotientGroup.eq_one_iff x).mpr hxZ)
            have hex_y : ∃ y : P, x * y * x⁻¹ * y⁻¹ ≠ 1 := by
              by_contra h; push Not at h
              apply hx_notZ
              rw [Subgroup.mem_center_iff]
              intro y
              have hy := h y
              have h1 : x * y * x⁻¹ = y := eq_of_mul_inv_eq_one hy
              calc y * x = x * y * x⁻¹ * x := by rw [h1]
                _ = x * y := by group
            rcases hex_y with ⟨y, hcomm_ne⟩
            let z := x * y * x⁻¹ * y⁻¹
            have hzZ : z ∈ Subgroup.center P := by
              rw [← QuotientGroup.eq_one_iff]
              have hqcomm : (QuotientGroup.mk x : P ⧸ Subgroup.center P) * QuotientGroup.mk y =
                  QuotientGroup.mk y * QuotientGroup.mk x :=
                (Subgroup.mem_center_iff.mp hqZ (QuotientGroup.mk y)).symm
              change QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) = 1
              simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
              rw [hqcomm]; group
            rcases hZScalar z hzZ with ⟨ζ, hζ⟩
            have hζ_ne1 : ζ ≠ 1 := by
              intro h1; subst h1
              have hρz1 : ρ z = 1 := LinearEquiv.ext fun v => by simpa using hζ v
              exact hcomm_ne (hρ (hρz1.trans (map_one ρ).symm))
            obtain ⟨k, hk⟩ := hP z
            have hζ_pow_rk : ζ ^ (r ^ k) = 1 := by
              obtain ⟨v, hv⟩ := exists_ne (0 : V)
              have hρpow : ∀ m : ℕ, (ρ (z ^ m)) v = (ζ ^ m).1 • v := by
                intro m; induction m with
                | zero => simp
                | succ m ih =>
                  rw [pow_succ', map_mul]
                  change (ρ z) ((ρ (z ^ m)) v) = _
                  rw [ih, map_smul, hζ v, smul_smul, ← Units.val_mul, ← pow_succ]
              have h1 := hρpow (r ^ k)
              rw [hk, map_one] at h1
              change v = (ζ ^ r ^ k).1 • v at h1
              exact Units.ext ((smul_left_injective K hv) (h1.symm.trans (one_smul K v).symm))
            have hζ_pow_d : ζ ^ d = 1 := by
              have hρz : (ρ z : V →ₗ[K] V) = ζ.1 • (1 : V →ₗ[K] V) :=
                LinearMap.ext fun v => hζ v
              have hdet_mul : ∀ a b : P,
                  (ρ (a * b) : V →ₗ[K] V) = (ρ a : V →ₗ[K] V) * (ρ b : V →ₗ[K] V) := by
                intro a b; ext v; simp [map_mul]
              have hdet1 : LinearMap.det (ρ z : V →ₗ[K] V) = 1 := by
                have hzdef : (ρ z : V →ₗ[K] V) =
                    (ρ x : V →ₗ[K] V) * (ρ y : V →ₗ[K] V) *
                    (ρ x⁻¹ : V →ₗ[K] V) * (ρ y⁻¹ : V →ₗ[K] V) := by
                  simp only [z, hdet_mul]
                rw [hzdef, map_mul, map_mul, map_mul]
                have hxinv : LinearMap.det (ρ x : V →ₗ[K] V) * LinearMap.det (ρ x⁻¹ : V →ₗ[K] V) = 1 := by
                  rw [← map_mul, ← hdet_mul, mul_inv_cancel, map_one]
                  exact map_one LinearMap.det
                have hyinv : LinearMap.det (ρ y : V →ₗ[K] V) * LinearMap.det (ρ y⁻¹ : V →ₗ[K] V) = 1 := by
                  rw [← map_mul, ← hdet_mul, mul_inv_cancel, map_one]
                  exact map_one LinearMap.det
                calc LinearMap.det (ρ x : V →ₗ[K] V) * LinearMap.det (ρ y : V →ₗ[K] V) *
                      LinearMap.det (ρ x⁻¹ : V →ₗ[K] V) * LinearMap.det (ρ y⁻¹ : V →ₗ[K] V)
                    = (LinearMap.det (ρ x : V →ₗ[K] V) * LinearMap.det (ρ x⁻¹ : V →ₗ[K] V)) *
                      (LinearMap.det (ρ y : V →ₗ[K] V) * LinearMap.det (ρ y⁻¹ : V →ₗ[K] V)) := by ring
                  _ = 1 := by rw [hxinv, hyinv, mul_one]
              rw [hρz, LinearMap.det_smul, map_one, mul_one, hdim] at hdet1
              exact Units.ext (by simpa using hdet1)
            have hcop : Nat.Coprime d (r ^ k) :=
              (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hdpos hdr)).symm.pow_right k
            have hord_dvd1 : orderOf ζ ∣ 1 := by
              rw [← hcop.gcd_eq_one]
              exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hζ_pow_d)
                (orderOf_dvd_of_pow_eq_one hζ_pow_rk)
            exact hζ_ne1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd1))
        · push Not at hZScalar
          rcases hZScalar with ⟨g, hgZ, hg_ns⟩
          let T : V →ₗ[K] V := ρ g
          obtain ⟨m, hm⟩ := hP g
          have hTpow : T ^ (r ^ m) = 1 := by
            have hpow : ∀ n : ℕ, T ^ n = (ρ (g ^ n) : V →ₗ[K] V) := by
              intro n; induction n with
              | zero => ext v; simp
              | succ n ih =>
                ext v
                rw [pow_succ', Module.End.mul_apply, ih, pow_succ', map_mul]
                rfl
            rw [hpow, hm, map_one]; rfl
          obtain ⟨ζ, hζ_eval⟩ := Module.End.exists_eigenvalue T
          have hker_nontriv : ∃ v : V, v ≠ 0 ∧ (T - ζ • (1 : V →ₗ[K] V)) v = 0 := by
            obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hζ_eval
            exact ⟨v, hv0, by simpa [Module.End.mem_eigenspace_iff, sub_eq_zero] using hv_mem⟩
          have hζ_pow : ζ ^ (r ^ m) = 1 := by
            rcases hker_nontriv with ⟨v, hv0, hv⟩
            have hTv : T v = ζ • v := sub_eq_zero.mp hv
            have hTp : ∀ n : ℕ, (T ^ n) v = (ζ ^ n) • v := by
              intro n; induction n with
              | zero => simp
              | succ n ih =>
                rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTv, smul_smul, ← pow_succ]
            have h1 := hTp (r ^ m)
            rw [hTpow, Module.End.one_apply] at h1
            exact (smul_left_injective K hv0) (h1.symm.trans (one_smul K v).symm)
          let V₁ : Submodule K V := LinearMap.ker (T - ζ • (1 : V →ₗ[K] V))
          let V₂ : Submodule K V := LinearMap.range (T - ζ • (1 : V →ₗ[K] V))
          have hcompl : IsCompl V₁ V₂ := sep_pow_sub_one_split hrK T hTpow ζ hζ_pow
          have hV₁_pos : 0 < Module.finrank K V₁ := by
            rw [Module.finrank_pos_iff, nontrivial_iff]
            rcases hker_nontriv with ⟨v, hv0, hv⟩
            exact ⟨⟨v, hv⟩, 0, fun h => hv0 (congr_arg Subtype.val h)⟩
          have hV₂_pos : 0 < Module.finrank K V₂ := by
            rw [Module.finrank_pos_iff, nontrivial_iff]
            have hζ_ne0 : ζ ≠ 0 := by
              intro h0; rw [h0] at hζ_pow
              have hpos : 0 < r ^ m := pow_pos hr.pos m
              rw [zero_pow hpos.ne'] at hζ_pow
              exact zero_ne_one hζ_pow
            rcases hg_ns (Units.mk0 ζ hζ_ne0) with ⟨v, hv⟩
            refine ⟨⟨(T - ζ • (1 : V →ₗ[K] V)) v, ⟨v, rfl⟩⟩, 0, fun h => hv ?_⟩
            exact sub_eq_zero.mp (congr_arg Subtype.val h)
          have hsum_dim : Module.finrank K V₁ + Module.finrank K V₂ = d := by
            have := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
            rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim] at this
            exact this.symm
          have hV₁_lt : Module.finrank K V₁ < d := by omega
          have hV₂_lt : Module.finrank K V₂ < d := by omega
          have hcomm_P : ∀ h : P, ∀ v : V, (T - ζ • (1 : V →ₗ[K] V)) (ρ h v) =
              ρ h ((T - ζ • (1 : V →ₗ[K] V)) v) := by
            intro h v
            have hgh : g * h = h * g := (Subgroup.mem_center_iff.mp hgZ h).symm
            have hTρ : T (ρ h v) = ρ h (T v) := by
              change ρ g (ρ h v) = ρ h (ρ g v)
              change (ρ g * ρ h) v = (ρ h * ρ g) v
              rw [← map_mul, ← map_mul, hgh]
            simp [hTρ, map_sub, map_smul]
          let ρ₁ : P →* (V₁ ≃ₗ[K] V₁) :=
            { toFun := fun h =>
                { toFun := fun v => ⟨ρ h v.1, by
                    rw [LinearMap.mem_ker, hcomm_P h v.1, v.2, map_zero]⟩
                  invFun := fun v => ⟨ρ h⁻¹ v.1, by
                    rw [LinearMap.mem_ker, hcomm_P h⁻¹ v.1, v.2, map_zero]⟩
                  left_inv := fun v => by
                    apply Subtype.ext
                    change (ρ h⁻¹ * ρ h) v.1 = v.1
                    rw [← map_mul, inv_mul_cancel, map_one]; rfl
                  right_inv := fun v => by
                    apply Subtype.ext
                    change (ρ h * ρ h⁻¹) v.1 = v.1
                    rw [← map_mul, mul_inv_cancel, map_one]; rfl
                  map_add' := fun u v => by apply Subtype.ext; exact map_add (ρ h) u.1 v.1
                  map_smul' := fun c v => by apply Subtype.ext; exact map_smul (ρ h) c v.1 }
              map_one' := by ext v; simp
              map_mul' := fun a b => by ext v; simp [map_mul] }
          let ρ₂ : P →* (V₂ ≃ₗ[K] V₂) :=
            { toFun := fun h =>
                { toFun := fun v => ⟨ρ h v.1, by
                    rcases v.2 with ⟨w, hw⟩
                    exact ⟨ρ h w, by rw [hcomm_P h w, hw]⟩⟩
                  invFun := fun v => ⟨ρ h⁻¹ v.1, by
                    rcases v.2 with ⟨w, hw⟩
                    exact ⟨ρ h⁻¹ w, by rw [hcomm_P h⁻¹ w, hw]⟩⟩
                  left_inv := fun v => by
                    apply Subtype.ext
                    change (ρ h⁻¹ * ρ h) v.1 = v.1
                    rw [← map_mul, inv_mul_cancel, map_one]; rfl
                  right_inv := fun v => by
                    apply Subtype.ext
                    change (ρ h * ρ h⁻¹) v.1 = v.1
                    rw [← map_mul, mul_inv_cancel, map_one]; rfl
                  map_add' := fun u v => by apply Subtype.ext; exact map_add (ρ h) u.1 v.1
                  map_smul' := fun c v => by apply Subtype.ext; exact map_smul (ρ h) c v.1 }
              map_one' := by ext v; simp
              map_mul' := fun a b => by ext v; simp [map_mul] }
          have hP₁ : IsPGroup r ρ₁.range :=
            IsPGroup.of_surjective hP ρ₁.rangeRestrict ρ₁.rangeRestrict_surjective
          have hP₂ : IsPGroup r ρ₂.range :=
            IsPGroup.of_surjective hP ρ₂.rangeRestrict ρ₂.rangeRestrict_surjective
          have _ : Finite ρ₁.range := Finite.of_surjective _ ρ₁.rangeRestrict_surjective
          have _ : Finite ρ₂.range := Finite.of_surjective _ ρ₂.rangeRestrict_surjective
          obtain ⟨φ₁, hφ₁⟩ := ih (Module.finrank K V₁) hV₁_lt rfl (lt_trans hV₁_lt hdr)
            ρ₁.range hP₁ (Subgroup.subtype _) Subtype.val_injective
          obtain ⟨φ₂, hφ₂⟩ := ih (Module.finrank K V₂) hV₂_lt rfl (lt_trans hV₂_lt hdr)
            ρ₂.range hP₂ (Subgroup.subtype _) Subtype.val_injective
          let eFin : Fin (Module.finrank K V₁) ⊕ Fin (Module.finrank K V₂) ≃ Fin d :=
            finSumFinEquiv.trans (finCongr hsum_dim)
          let φ : P →* (Fin d → Kˣ) :=
            { toFun := fun h i =>
                match eFin.symm i with
                | Sum.inl i₁ => φ₁ (ρ₁.rangeRestrict h) i₁
                | Sum.inr i₂ => φ₂ (ρ₂.rangeRestrict h) i₂
              map_one' := by
                funext i; cases eFin.symm i with
                | inl i₁ => simp
                | inr i₂ => simp
              map_mul' := fun a b => by
                funext i; cases h : eFin.symm i with
                | inl i₁ => simp [h]
                | inr i₂ => simp [h] }
          refine ⟨φ, fun a b hab => hρ (LinearEquiv.ext fun v => ?_)⟩
          have h1 : ρ₁ a = ρ₁ b := by
            have hφ1eq : φ₁ (ρ₁.rangeRestrict a) = φ₁ (ρ₁.rangeRestrict b) := by
              funext i₁
              have := congr_fun hab (eFin (Sum.inl i₁))
              simpa [φ] using this
            exact congr_arg Subtype.val (hφ₁ hφ1eq)
          have h2 : ρ₂ a = ρ₂ b := by
            have hφ2eq : φ₂ (ρ₂.rangeRestrict a) = φ₂ (ρ₂.rangeRestrict b) := by
              funext i₂
              have := congr_fun hab (eFin (Sum.inr i₂))
              simpa [φ] using this
            exact congr_arg Subtype.val (hφ₂ hφ2eq)
          have hv : v ∈ V₁ ⊔ V₂ := by rw [hcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          rw [map_add, map_add]
          have eq1 : ρ a v₁ = ρ b v₁ :=
            congr_arg Subtype.val (LinearEquiv.congr_fun h1 ⟨v₁, hv₁⟩)
          have eq2 : ρ a v₂ = ρ b v₂ :=
            congr_arg Subtype.val (LinearEquiv.congr_fun h2 ⟨v₂, hv₂⟩)
          rw [eq1, eq2]

private lemma card_r_torsion_units_le {K : Type*} [Field K] [DecidableEq K] {r : ℕ} (hr : 0 < r)
    (H : Subgroup Kˣ) [Fintype H] :
    Fintype.card { x : H // x ^ r = 1 } ≤ r := by
  classical
  let f : { x : H // x ^ r = 1 } → K := fun x => (x.1.1 : K)
  have hf_inj : Function.Injective f := fun a b hab =>
    Subtype.ext (Subtype.ext (Units.ext hab))
  let S : Finset K := Finset.univ.image f
  have hcard_eq : Fintype.card { x : H // x ^ r = 1 } = S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  rw [hcard_eq]
  let P : Polynomial K := Polynomial.X ^ r - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun q : Polynomial K => q.coeff r) h0
    simp [P, Polynomial.coeff_one, hr.ne'] at hcoeff
  have hsub : S.val ⊆ P.roots := by
    intro c hc
    rw [Finset.mem_val, Finset.mem_image] at hc
    rcases hc with ⟨⟨x, hx⟩, _, rfl⟩
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, f]
    have hx' : (x.1 : K) ^ r = 1 := by
      have := congr_arg (fun u : H => (u.1 : K)) hx
      simpa using this
    rw [hx', sub_self]
  have hle_roots : S.card ≤ P.roots.card := by
    have hnd : S.val.Nodup := S.nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
  have hdeg : P.natDegree ≤ r := by
    exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  exact le_trans hle_roots (le_trans (Polynomial.card_roots' P) hdeg)

theorem gl_pgroup_no_elem_abelian_rank_gt (r d : ℕ) (F : Type*) [Field F]
    (hr : Nat.Prime r) (hdr : d < r) (hrF : (r : F) ≠ 0)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) F))
    (hP : IsPGroup r P) (hPfin : Finite P) :
    ¬ HasSection P (Multiplicative (Fin (d + 1) → ZMod r)) := by
  classical
  have _ : NeZero r := ⟨hr.ne_zero⟩
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have hrK : (r : K) ≠ 0 := by
    intro h0
    have h1 : ι (r : F) = 0 := by simpa using h0
    exact hrF ((map_eq_zero ι).mp h1)
  have hmap1 : (1 : Matrix (Fin d) (Fin d) F).map ι = 1 := by
    ext i j; simp [Matrix.one_apply]
  let ρ : P →* ((Fin d → K) ≃ₗ[K] (Fin d → K)) :=
    { toFun := fun g =>
        LinearEquiv.ofLinearMap
          (Matrix.toLin' (g.1.1.map ι))
          (Matrix.toLin' (g.1.inv.map ι))
          (by rw [← Matrix.toLin'_mul, ← Matrix.map_mul, g.1.val_inv, hmap1, Matrix.toLin'_one])
          (by rw [← Matrix.toLin'_mul, ← Matrix.map_mul, g.1.inv_val, hmap1, Matrix.toLin'_one])
      map_one' := by
        apply LinearEquiv.ext; intro v; simp [hmap1]
      map_mul' := fun a b => by
        apply LinearEquiv.ext; intro v
        change Matrix.toLin' ((a.1.1 * b.1.1).map ι) v =
          Matrix.toLin' (a.1.1.map ι) (Matrix.toLin' (b.1.1.map ι) v)
        rw [Matrix.map_mul, Matrix.toLin'_mul]; rfl }
  have hρ_inj : Function.Injective ρ := by
    intro a b hab
    apply Subtype.ext; apply Units.ext; ext i j
    have hlin : Matrix.toLin' (a.1.1.map ι) = Matrix.toLin' (b.1.1.map ι) := by
      apply LinearMap.ext; intro v; exact LinearEquiv.congr_fun hab v
    have hmat : a.1.1.map ι = b.1.1.map ι := Matrix.toLin'.injective hlin
    exact ι.injective (congr_fun (congr_fun hmat i) j)
  obtain ⟨φ, hφ_inj⟩ := pgroup_embeds_torus_of_lt_prime hr hrK d (V := Fin d → K)
    (Module.finrank_fin_fun K) hdr P hP ρ hρ_inj
  rintro ⟨H, f, hf⟩
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype H := Fintype.ofFinite H
  have hcommH : ∀ x y : H, x * y = y * x := fun x y => by
    apply Subtype.ext; apply hφ_inj
    funext i
    simp only [Subgroup.coe_mul, map_mul, Pi.mul_apply]
    exact mul_comm _ _
  let powR : H →* H :=
    { toFun := fun x => x ^ r
      map_one' := one_pow r
      map_mul' := fun x y => Commute.mul_pow (hcommH x y) r }
  have hpow_norm : powR.range.Normal := by
    constructor; intro n hn g
    rw [hcommH g n, mul_inv_cancel_right]; exact hn
  have hpow_le_ker : powR.range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker]
    change f (x ^ r) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    funext i
    simp [toAdd_pow]
  have hcard_E_le : Fintype.card (Multiplicative (Fin (d + 1) → ZMod r)) ≤
      Fintype.card (H ⧸ powR.range) := by
    let g : H ⧸ powR.range →* Multiplicative (Fin (d + 1) → ZMod r) :=
      QuotientGroup.lift powR.range f hpow_le_ker
    have hg : Function.Surjective g := fun y => by
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨QuotientGroup.mk x, rfl⟩
    exact Fintype.card_le_of_surjective g hg
  have hcard_eq : Fintype.card (H ⧸ powR.range) = Fintype.card powR.ker := by
    have h1 : Fintype.card H = Fintype.card powR.ker * Fintype.card powR.range := by
      have e := QuotientGroup.quotientKerEquivRange powR
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup powR.ker
      simp only [Nat.card_eq_fintype_card] at hlag
      rw [Fintype.card_congr e.toEquiv, mul_comm] at hlag
      exact hlag
    have h2 : Fintype.card H = Fintype.card (H ⧸ powR.range) * Fintype.card powR.range := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup powR.range
      simpa only [Nat.card_eq_fintype_card] using hlag
    have hpos : 0 < Fintype.card powR.range := Fintype.card_pos
    exact Nat.eq_of_mul_eq_mul_right hpos (h2.symm.trans h1)
  let proj_i (i : Fin d) : H →* Kˣ := (Pi.evalMonoidHom (fun _ : Fin d => Kˣ) i).comp
    (φ.comp H.subtype)
  have hker_le : Fintype.card powR.ker ≤ r ^ d := by
    let ψ : powR.ker → (i : Fin d) → { u : (proj_i i).range // u ^ r = 1 } :=
      fun x i => ⟨⟨proj_i i x.1, ⟨x.1, rfl⟩⟩, by
        apply Subtype.ext
        change (proj_i i x.1) ^ r = 1
        have hx : x.1 ^ r = 1 := x.2
        rw [← map_pow, hx, map_one]⟩
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext; apply hφ_inj
      funext i
      exact congr_arg (fun w => w.1.1) (congr_fun hab i)
    calc Fintype.card powR.ker
        ≤ Fintype.card ((i : Fin d) → { u : (proj_i i).range // u ^ r = 1 }) :=
          Fintype.card_le_of_injective ψ hψ_inj
      _ = ∏ i : Fin d, Fintype.card { u : (proj_i i).range // u ^ r = 1 } :=
          Fintype.card_pi
      _ ≤ ∏ _i : Fin d, r := by
          refine Finset.prod_le_prod fun i _ => ?_
          exact card_r_torsion_units_le hr.pos (proj_i i).range
      _ = r ^ d := by simp
  have hcard_E : Fintype.card (Multiplicative (Fin (d + 1) → ZMod r)) = r ^ (d + 1) := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hcard_E, hcard_eq] at hcard_E_le
  have hcontra : r ^ (d + 1) ≤ r ^ d := le_trans hcard_E_le hker_le
  have hlt : r ^ d < r ^ (d + 1) := Nat.pow_lt_pow_right hr.one_lt (Nat.lt_succ_self d)
  omega

/-! ### Part 4: Congruence Kernel is a `p`-Group -/

theorem congruence_kernel_isPGroup (p k d : ℕ) (hp : Nat.Prime p) :
    IsPGroup p (Matrix.GeneralLinearGroup.map
      (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)) :
      Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (k + 1))) →*
      Matrix.GeneralLinearGroup (Fin d) (ZMod p)).ker := by
  classical
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  let K := (Matrix.GeneralLinearGroup.map red :
    Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (k + 1))) →*
    Matrix.GeneralLinearGroup (Fin d) (ZMod p)).ker
  have hnilp : ∀ (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (k + 1)))),
      (∀ i j, red (M i j) = 0) → M ^ (k + 1) = 0 := by
    intro M hM
    have hMp : ∃ N : Matrix (Fin d) (Fin d) (ZMod (p ^ (k + 1))), M = (p : ZMod (p ^ (k + 1))) • N := by
      have hent : ∀ i j, ∃ x : ZMod (p ^ (k + 1)), M i j = (p : ZMod (p ^ (k + 1))) * x := by
        intro i j
        have h0 := hM i j
        have hdvd : p ∣ (M i j).val := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [red, ZMod.castHom_apply] using h0
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(q : ZMod (p ^ (k + 1))), ?_⟩
        have hval := ZMod.natCast_zmod_val (M i j)
        rw [← hval, hq, Nat.cast_mul]
      choose N hN using hent
      exact ⟨N, by ext i j; exact hN i j⟩
    rcases hMp with ⟨N, rfl⟩
    rw [smul_pow, show ((p : ZMod (p ^ (k + 1))) ^ (k + 1)) = 0 by
      rw [← Nat.cast_pow, ZMod.natCast_self], zero_smul]
  have hisUnit : ∀ (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (k + 1)))),
      (∀ i j, red (M i j) = 0) → IsUnit ((1 : Matrix (Fin d) (Fin d) (ZMod (p ^ (k + 1)))) + M) := by
    intro M hM
    let invM := ∑ j ∈ Finset.range (k + 1), (-M) ^ j
    have hmul : (1 + M) * invM = 1 := by
      have hgeom : (1 + M) * invM = 1 - (-M) ^ (k + 1) := by
        dsimp only [invM]
        rw [add_mul, one_mul, Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ]
        have heq : ∑ j ∈ Finset.range k, (-M) ^ (j + 1) + ∑ j ∈ Finset.range k, M * (-M) ^ j = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [pow_succ' (-M) j, neg_mul, neg_add_cancel]
        have hlast : M * (-M) ^ k = -((-M) ^ (k + 1)) := by
          rw [pow_succ' (-M) k, neg_mul, neg_neg]
        simp only [pow_zero]
        rw [hlast]
        calc (∑ x ∈ Finset.range k, (-M) ^ (x + 1)) + 1 +
              ((∑ x ∈ Finset.range k, M * (-M) ^ x) + -(-M) ^ (k + 1))
            = (∑ x ∈ Finset.range k, (-M) ^ (x + 1) + ∑ x ∈ Finset.range k, M * (-M) ^ x) +
              (1 - (-M) ^ (k + 1)) := by abel
          _ = 1 - (-M) ^ (k + 1) := by rw [heq, zero_add]
      rw [hgeom, neg_pow, hnilp M hM, mul_zero, sub_zero]
    have hmul' : invM * (1 + M) = 1 := by
      have hcomm : Commute (1 + M) invM := by
        simp only [invM, Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : Commute M (-M) := by simp [Commute, SemiconjBy]
        exact (Commute.one_left _).add_left (this.pow_right j)
      rw [← hcomm.eq, hmul]
    exact ⟨⟨1 + M, invM, hmul, hmul'⟩, rfl⟩
  let MatZero := { M : Matrix (Fin d) (Fin d) (ZMod (p ^ (k + 1))) // ∀ i j, red (M i j) = 0 }
  let e : K ≃ MatZero :=
    { toFun := fun g => ⟨g.1.1 - 1, fun i j => by
        have hg : (Matrix.GeneralLinearGroup.map red g.1).1 = 1 := congr_arg Units.val g.2
        have hij := congr_fun (congr_fun hg i) j
        simp only [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply] at hij
        rw [Matrix.sub_apply, map_sub, hij, Matrix.one_apply]
        split_ifs <;> simp⟩
      invFun := fun M => ⟨(hisUnit M.1 M.2).unit, by
        apply Units.ext; ext i j
        simp only [Matrix.GeneralLinearGroup.map_apply, IsUnit.unit_spec,
          Matrix.add_apply, map_add, M.2 i j, add_zero]
        change red ((1 : Matrix (Fin d) (Fin d) (ZMod (p ^ (k + 1)))) i j) =
          (1 : Matrix (Fin d) (Fin d) (ZMod p)) i j
        simp only [Matrix.one_apply]
        split_ifs <;> simp⟩
      left_inv := fun g => by apply Subtype.ext; apply Units.ext; simp
      right_inv := fun M => by apply Subtype.ext; simp }
  have hcard_ent : Fintype.card { x : ZMod (p ^ (k + 1)) // red x = 0 } = p ^ k := by
    have _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let φ : ZMod (p ^ k) → { x : ZMod (p ^ (k + 1)) // red x = 0 } := fun y =>
      ⟨(p * y.val : ℕ), by
        simp [red, ZMod.castHom_apply, Nat.cast_mul]⟩
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro a b hab
        have h1 := congr_arg Subtype.val hab
        have hlt_a : p * a.val < p ^ (k + 1) := by
          rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hp.pos
        have hlt_b : p * b.val < p ^ (k + 1) := by
          rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) hp.pos
        have hval : (p * a.val) % p ^ (k + 1) = (p * b.val) % p ^ (k + 1) := by
          have h2 : ((p * a.val : ℕ) : ZMod (p ^ (k + 1))).val =
              ((p * b.val : ℕ) : ZMod (p ^ (k + 1))).val := congr_arg ZMod.val h1
          simpa only [ZMod.val_natCast] using h2
        rw [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hval
        exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos hval)
      · rintro ⟨x, hx⟩
        have hdvd : p ∣ x.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [red, ZMod.castHom_apply] using hx
        rcases hdvd with ⟨q, hq⟩
        have hqlt : q < p ^ k := by
          have hxlt : x.val < p ^ (k + 1) := ZMod.val_lt x
          rw [hq, pow_succ'] at hxlt
          exact Nat.lt_of_mul_lt_mul_left hxlt
        refine ⟨(q : ZMod (p ^ k)), Subtype.ext ?_⟩
        change ((p * (q : ZMod (p ^ k)).val : ℕ) : ZMod (p ^ (k + 1))) = x
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
    rw [← Fintype.card_of_bijective hφ_bij, ZMod.card]
  have hcard_mat : Fintype.card MatZero = p ^ (k * (d * d)) := by
    let e2 : MatZero ≃ (Fin d × Fin d → { x : ZMod (p ^ (k + 1)) // red x = 0 }) :=
      { toFun := fun M p' => ⟨M.1 p'.1 p'.2, M.2 p'.1 p'.2⟩
        invFun := fun f => ⟨fun i j => (f (i, j)).1, fun i j => (f (i, j)).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e2, Fintype.card_fun, hcard_ent, Fintype.card_prod, Fintype.card_fin,
      ← pow_mul]
  have _ : Fact (Nat.Prime p) := ⟨hp⟩
  rw [IsPGroup.iff_card]
  refine ⟨k * (d * d), ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, hcard_mat]

/-! ### Part 5: Uniform Alternating-Section Exclusion Threshold `n₀` -/

private lemma card_alternating_gt (n m : ℕ) (h5 : 5 ≤ n) (hm : m + 3 ≤ n) :
    m < Fintype.card (alternatingGroup (Fin n)) := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h2card : 2 * Fintype.card (alternatingGroup (Fin n)) = Nat.factorial n := by
    rw [two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  have hfac : 2 * (m + 1) ≤ Nat.factorial n := by
    have hstep : 2 * (m + 3) ≤ Nat.factorial (m + 3) := by
      induction m with
      | zero => decide
      | succ m ih =>
        rw [Nat.factorial_succ]
        have : 2 ≤ Nat.factorial (m + 3) := by omega
        nlinarith
    have hmono : Nat.factorial (m + 3) ≤ Nat.factorial n := Nat.factorial_le hm
    omega
  omega

private lemma lift_surj_pgroup {G E : Type*} [Group G] [Group E] [Fintype G] [Fintype E]
    {r : ℕ} (hr : Nat.Prime r) (hE : IsPGroup r E)
    (f : G →* E) (hf : Function.Surjective f) :
    ∃ (P : Subgroup G), IsPGroup r P ∧ Function.Surjective (f.comp P.subtype) := by
  have _ : Fact (Nat.Prime r) := ⟨hr⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow r G))
  refine ⟨S.toSubgroup, S.isPGroup', ?_⟩
  let im : Subgroup E := S.toSubgroup.map f
  classical
  have him_top : im = ⊤ := by
    have hidx_dvd_E : im.index ∣ Fintype.card E := by
      have hlag := im.card_mul_index
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm] at hlag
      exact ⟨Fintype.card im, hlag.symm⟩
    have hidx_dvd_G : im.index ∣ S.toSubgroup.index := by
      have hle : S.toSubgroup ≤ im.comap f := fun x hx => Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
      have hdvd : (im.comap f).index ∣ S.toSubgroup.index := Subgroup.index_dvd_of_le hle
      have heq : (im.comap f).index = im.index := Subgroup.index_comap_of_surjective im hf
      rwa [heq] at hdvd
    have hcop : Nat.Coprime (Fintype.card E) S.toSubgroup.index := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hE
      rw [← Nat.card_eq_fintype_card, hk]
      have hnotdvd : ¬ r ∣ S.toSubgroup.index := S.not_dvd_index
      exact (hr.coprime_iff_not_dvd.mpr hnotdvd).pow_left k
    have hidx1 : im.index = 1 :=
      Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hidx_dvd_E hidx_dvd_G)
    exact Subgroup.index_eq_one.mp hidx1
  intro y
  have hy : y ∈ im := by rw [him_top]; trivial
  rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem sec_6_2_alternating_section_exclusion_proved :
    (∀ (S : Type*) [Group S], IsSimpleGroup S → (¬ ∀ a b : S, a * b = b * a) →
      (∀ (G : Type*) [Group G] (H : Subgroup G), ¬ HasSection G S → ¬ HasSection H S) ∧
      (∀ (G Q : Type*) [Group G] [Group Q] (f : G →* Q),
        Function.Surjective f → ¬ HasSection G S → ¬ HasSection Q S) ∧
      (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
        ¬ HasSection N S → ¬ HasSection (G ⧸ N) S → ¬ HasSection G S) ∧
      (∀ (m : ℕ) (G : Fin m → Type*) [∀ i, Group (G i)],
        (∀ i, ¬ HasSection (G i) S) → ¬ HasSection (∀ i, G i) S) ∧
      (∀ (G : Type*) [Group G], Group.IsSolvable G → ¬ HasSection G S)) ∧
    (∀ (r d n : ℕ), Nat.Prime r → 2 < r → r * (d + 1) ≤ n →
      HasSection (alternatingGroup (Fin n)) (Multiplicative (Fin (d + 1) → ZMod r))) ∧
    (∀ (r d : ℕ) (F : Type*) [Field F], Nat.Prime r → d < r → (r : F) ≠ 0 →
      ∀ (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) F)),
        IsPGroup r P → Finite P →
        ¬ HasSection P (Multiplicative (Fin (d + 1) → ZMod r))) ∧
    (∀ (p k d : ℕ), Nat.Prime p →
      IsPGroup p (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)) :
        Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (k + 1))) →*
        Matrix.GeneralLinearGroup (Fin d) (ZMod p)).ker) ∧
    (∀ (d m : ℕ), 1 ≤ d → ∃ n₀ : ℕ, 5 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ (p k : ℕ), Nat.Prime p →
        ¬ HasSection (Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (k + 1))))
          (alternatingGroup (Fin n))) ∧
      (∀ (Q : Type*) [Group Q] [Fintype Q], Fintype.card Q ≤ m →
        ¬ HasSection Q (alternatingGroup (Fin n)))) := by
  refine ⟨fun S _ hS hnonab =>
    ⟨fun _ _ H hG hH => hG (hasSection_subgroup H hH),
     fun _ _ _ _ f hf hG hQ => hG (hasSection_of_surj f hf hQ),
     fun _ _ N _ hN hQ => hasSection_extension hS N hN hQ,
     fun m G _ hG => hasSection_pi hS hnonab m G hG,
     fun _ _ hsolv => not_hasSection_solvable hS hnonab hsolv⟩,
    alternating_has_elem_abelian_section,
    gl_pgroup_no_elem_abelian_rank_gt,
    congruence_kernel_isPGroup, ?_⟩
  intro d m hd
  obtain ⟨a, ha_ge, ha⟩ := Nat.exists_infinite_primes (max 3 (d + 1))
  obtain ⟨b, hb_ge, hb⟩ := Nat.exists_infinite_primes (a + 1)
  have ha2 : 2 < a := by have := le_trans (le_max_left 3 (d + 1)) ha_ge; omega
  have had : d < a := by have := le_trans (le_max_right 3 (d + 1)) ha_ge; omega
  have hab : a < b := by omega
  have hb2 : 2 < b := by omega
  have hbd : d < b := by omega
  refine ⟨max 5 (max (b * (d + 1)) (m + 3)), le_max_left _ _, fun n hn => ?_⟩
  have hn5 : 5 ≤ n := le_trans (le_max_left _ _) hn
  have hnb : b * (d + 1) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hna : a * (d + 1) ≤ n := le_trans (Nat.mul_le_mul_right _ hab.le) hnb
  have hnm : m + 3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hS : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn5)
  have hnonab : ¬ ∀ x y : alternatingGroup (Fin n), x * y = y * x := by
    intro hcomm
    let f0 : Fin n := ⟨0, by omega⟩
    let f1 : Fin n := ⟨1, by omega⟩
    let f2 : Fin n := ⟨2, by omega⟩
    let f3 : Fin n := ⟨3, by omega⟩
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap f0 f1 * Equiv.swap f1 f2
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap f1 f2 * Equiv.swap f2 f3
    have hσ₁ : σ₁ ∈ alternatingGroup (Fin n) := by
      simp [Equiv.Perm.mem_alternatingGroup, σ₁, f0, f1, f2]
    have hσ₂ : σ₂ ∈ alternatingGroup (Fin n) := by
      simp [Equiv.Perm.mem_alternatingGroup, σ₂, f1, f2, f3]
    have hmul := congr_arg Subtype.val (hcomm ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩)
    have h0 := congr_fun (congr_arg DFunLike.coe hmul) f0
    simp [σ₁, σ₂, f0, f1, f2, f3, Equiv.swap_apply_def] at h0
  constructor
  · intro p k hp
    have _ : Fact (Nat.Prime p) := ⟨hp⟩
    have hpick : ∃ r : ℕ, Nat.Prime r ∧ 2 < r ∧ d < r ∧ r * (d + 1) ≤ n ∧ r ≠ p := by
      by_cases hap : a = p
      · exact ⟨b, hb, hb2, hbd, hnb, by omega⟩
      · exact ⟨a, ha, ha2, had, hna, hap⟩
    rcases hpick with ⟨r, hr, hr2, hdr, hrn, hrp⟩
    have hrZ : (r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := (Nat.prime_dvd_prime_iff_eq hp hr).mp hdvd
      exact hrp this.symm
    have hno_modp : ¬ HasSection (Matrix.GeneralLinearGroup (Fin d) (ZMod p))
        (alternatingGroup (Fin n)) := by
      intro hsec
      have hAn_E := alternating_has_elem_abelian_section r d n hr hr2 hrn
      rcases hsec with ⟨H, fH, hfH⟩
      rcases hAn_E with ⟨K', fK', hfK'⟩
      have hE_sec : HasSection (Matrix.GeneralLinearGroup (Fin d) (ZMod p))
          (Multiplicative (Fin (d + 1) → ZMod r)) :=
        hasSection_subgroup H (hasSection_of_surj fH hfH ⟨K', fK', hfK'⟩)
      rcases hE_sec with ⟨M, fM, hfM⟩
      have _ : NeZero r := ⟨hr.ne_zero⟩
      have _ : Fact (Nat.Prime r) := ⟨hr⟩
      let _ : Fintype M := Fintype.ofFinite M
      have hE_pg : IsPGroup r (Multiplicative (Fin (d + 1) → ZMod r)) := by
        rw [IsPGroup.iff_card]
        refine ⟨d + 1, ?_⟩
        rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
      obtain ⟨P, hP_pg, hP_surj⟩ := lift_surj_pgroup hr hE_pg fM hfM
      let P' : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := P.map M.subtype
      have hP'_pg : IsPGroup r P' := hP_pg.map M.subtype
      have hP'_sec : HasSection P' (Multiplicative (Fin (d + 1) → ZMod r)) := by
        let eP : P ≃* P' := MulEquiv.ofBijective (M.subtype.subgroupMap P)
          ⟨fun a b hab => Subtype.ext (Subtype.ext (by
              have := congr_arg Subtype.val hab
              exact this)),
           fun ⟨y, hy⟩ => by
            rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
            exact ⟨⟨x, hx⟩, rfl⟩⟩
        exact ⟨⊤, (fM.comp P.subtype).comp (eP.symm.toMonoidHom.comp (Subgroup.subtype ⊤)),
          hP_surj.comp (eP.symm.surjective.comp fun x => ⟨⟨x, trivial⟩, rfl⟩)⟩
      exact gl_pgroup_no_elem_abelian_rank_gt r d (ZMod p) hr hdr hrZ P' hP'_pg
        (inferInstance : Finite P') hP'_sec
    let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
    let mapRed : Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (k + 1))) →*
        Matrix.GeneralLinearGroup (Fin d) (ZMod p) :=
      Matrix.GeneralLinearGroup.map red
    have hker_pg : IsPGroup p mapRed.ker := congruence_kernel_isPGroup p k d hp
    let _ : Fintype mapRed.ker := Fintype.ofFinite _
    have hker_solv : Group.IsSolvable mapRed.ker := by
      have _ : Group.IsNilpotent mapRed.ker := hker_pg.isNilpotent
      infer_instance
    have hno_ker : ¬ HasSection mapRed.ker (alternatingGroup (Fin n)) :=
      not_hasSection_solvable hS hnonab hker_solv
    have hno_quot : ¬ HasSection
        (Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (k + 1))) ⧸ mapRed.ker)
        (alternatingGroup (Fin n)) := by
      let e := QuotientGroup.quotientKerEquivRange mapRed
      intro hq
      exact hno_modp (hasSection_subgroup mapRed.range
        (hasSection_of_surj e.symm.toMonoidHom e.symm.surjective hq))
    exact hasSection_extension hS mapRed.ker hno_ker hno_quot
  · intro Q _ _ hQm
    rintro ⟨H, f, hf⟩
    let _ : Fintype H := Fintype.ofFinite H
    have hle1 : Fintype.card (alternatingGroup (Fin n)) ≤ Fintype.card H :=
      Fintype.card_le_of_surjective f hf
    have hle2 : Fintype.card H ≤ Fintype.card Q :=
      Fintype.card_le_of_injective H.subtype Subtype.val_injective
    have hgt := card_alternating_gt n m hn5 hnm
    omega

end AbSurfStrongTate
