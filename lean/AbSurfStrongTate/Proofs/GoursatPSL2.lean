-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.GroupTheory.Goursat
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! A subdirect product of two perfect central extensions of a simple group
is full unless the two projective images are related by an automorphism. -/

public section
namespace AbSurfStrongTate
open scoped commutatorElement
open Subgroup

section
variable {G L : Type*} [Group G] [Group L] [Group.IsPerfect G]
  [IsSimpleGroup (G ⧸ center G)]

private theorem centralKernel (f g : L →* G) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ¬ ∀ x y, ∃ z, f z = x ∧ g z = y) :
    f.ker.map g ≤ center G := by
  let N := f.ker.map g
  have hn : N.Normal := Subgroup.Normal.map inferInstance g hg
  let q := QuotientGroup.mk' (center G)
  have hm : (N.map q).Normal :=
    Subgroup.Normal.map hn q (QuotientGroup.mk'_surjective _)
  rcases hm.eq_bot_or_eq_top with hb | ht
  · have := (Subgroup.map_eq_bot_iff _).mp hb
    unfold q at this
    rwa [QuotientGroup.ker_mk'] at this
  · have hs : N ⊔ center G = ⊤ := by
      rw [sup_comm, ← QuotientGroup.comap_map_mk', ht, Subgroup.comap_top]
    have hc := Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hs
    rw [Group.IsPerfect.commutator_eq_top] at hc
    exfalso
    apply h
    intro x y
    obtain ⟨z, rfl⟩ := hf x
    obtain ⟨w, hw, hw'⟩ := hc (Subgroup.mem_top ((g z)⁻¹ * y))
    refine ⟨z * w, ?_, ?_⟩
    · rw [map_mul, MonoidHom.mem_ker.mp hw, mul_one]
    · rw [map_mul, hw', mul_inv_cancel_left]

private theorem passesCenter (f g : L →* G) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ¬ ∀ x y, ∃ z, f z = x ∧ g z = y)
    (z : L) (hz : f z ∈ center G) : g z ∈ center G := by
  rw [← Group.IsPerfect.upperCentralSeries_eq_center G (n := 1+1) (by decide), mem_upperCentralSeries_succ_iff,
    upperCentralSeries_one]
  intro y
  obtain ⟨w, rfl⟩ := hg y
  apply centralKernel f g hf hg h
  refine ⟨⁅z,w⁆, ?_, map_commutatorElement ..⟩
  change f ⁅z,w⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp hz _).symm

private theorem projectiveGraph (f g : L →* G) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ¬ ∀ x y, ∃ z, f z = x ∧ g z = y) :
    ∃ σ : (G ⧸ center G) ≃* (G ⧸ center G),
      ∀ z, σ (QuotientGroup.mk (f z)) = QuotientGroup.mk (g z) := by
  let q := QuotientGroup.mk' (center G)
  let m := (q.comp f).prod (q.comp g)
  have he (x y : L) : (m x).1 = (m y).1 ↔ (m x).2 = (m y).2 := by
    change (QuotientGroup.mk (f x) : G ⧸ center G) = QuotientGroup.mk (f y) ↔
      (QuotientGroup.mk (g x) : G ⧸ center G) = QuotientGroup.mk (g y)
    rw [QuotientGroup.eq_iff_div_mem, QuotientGroup.eq_iff_div_mem, ← map_div, ← map_div]
    exact ⟨passesCenter f g hf hg h _, passesCenter g f hg hf
      (fun hs => h fun u v => by obtain ⟨z,hv,hu⟩ := hs v u; exact ⟨z,hu,hv⟩) _⟩
  have hq := QuotientGroup.mk'_surjective (center G)
  obtain ⟨σ, hs⟩ := MonoidHom.exists_mulEquiv_range_eq_graph (f := m)
    (hq.comp hf) (hq.comp hg) he
  refine ⟨σ, fun z => ?_⟩
  have hm : m z ∈ σ.toMonoidHom.graph := by rw [← hs]; exact ⟨z,rfl⟩
  exact MonoidHom.mem_graph.mp hm

end

private theorem scalarCentralizer {K : Type*} [Field K] (A : Matrix.GeneralLinearGroup (Fin 2) K)
    (h : ∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
      ∃ c : K, A.1 * g.1 = c • (g.1 * A.1)) :
    ∃ c : K, A.1 = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨u, hu⟩ := h (elemUpper 1)
  obtain ⟨v, hv⟩ := h (elemLower 1)
  have h₁ := congrArg (fun M => M 1 0) hu
  have h₂ := congrArg (fun M => M 1 1) hu
  have h₃ := congrArg (fun M => M 0 0) hu
  have h₄ := congrArg (fun M => M 0 1) hu
  have h₅ := congrArg (fun M => M 0 1) hv
  have h₆ := congrArg (fun M => M 0 0) hv
  simp [elemUpper, elemLower, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h₁ h₂ h₃ h₄ h₅ h₆
  have h10 : A.1 1 0 = 0 := by
    by_contra hn
    have he : 1 = u := mul_right_cancel₀ hn (by rw [one_mul]; exact h₁)
    rw [← he, one_mul] at h₂
    exact hn (by linear_combination h₂)
  have h01 : A.1 0 1 = 0 := by
    by_contra hn
    have he : 1 = v := mul_right_cancel₀ hn (by rw [one_mul]; exact h₅)
    rw [← he, one_mul] at h₆
    exact hn (by linear_combination h₆)
  simp [h10,h01] at h₂ h₄
  refine ⟨A.1 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10,h01]
  exact h₄.trans h₂.symm

private theorem graphSL {K : Type*} [Field K] (a : K) (ha : a ≠ 0) (hs : a ^ 2 ≠ 1)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K × Matrix.SpecialLinearGroup (Fin 2) K))
    (h₁ : Function.Surjective ((MonoidHom.fst _ _).comp H.subtype))
    (h₂ : Function.Surjective ((MonoidHom.snd _ _).comp H.subtype)) (hH : H ≠ ⊤) :
    ∃ σ : PSL2 K ≃* PSL2 K, ∀ p ∈ H, σ (QuotientGroup.mk p.1) = QuotientGroup.mk p.2 := by
    have hpf : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 2) K) :=
      ⟨Matrix.SL2.commutator_eq_top ha hs⟩
    have hsim : IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) K ⧸
        center (Matrix.SpecialLinearGroup (Fin 2) K)) :=
      Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' (F := K) ⟨a, ha, hs⟩
    let f := (MonoidHom.fst _ _).comp H.subtype
    let g := (MonoidHom.snd _ _).comp H.subtype
    have hn : ¬ ∀ x y, ∃ z, f z = x ∧ g z = y := by
      intro h
      apply hH
      apply top_unique
      rintro ⟨x,y⟩ _
      obtain ⟨z,rfl,rfl⟩ := h x y
      exact z.2
    obtain ⟨σ,hσ⟩ := projectiveGraph f g h₁ h₂ hn
    exact ⟨σ, fun p hp => hσ ⟨p,hp⟩⟩

theorem sec_2_2_goursat_psl2_joint_image_proved :
    (∀ (G₁ G₂ : Type*) [Group G₁] [Group G₂] (H : Subgroup (G₁ × G₂)),
      Function.Surjective (MonoidHom.fst G₁ G₂ |>.comp H.subtype) →
      Function.Surjective (MonoidHom.snd G₁ G₂ |>.comp H.subtype) →
      let N₁ : Subgroup G₁ := H.comap (MonoidHom.inl G₁ G₂)
      let N₂ : Subgroup G₂ := H.comap (MonoidHom.inr G₁ G₂)
      ∃ (_ : N₁.Normal) (_ : N₂.Normal), Nonempty ((G₁ ⧸ N₁) ≃* (G₂ ⧸ N₂))) ∧
    (∀ (K : Type*) [Field K] (A : Matrix.GeneralLinearGroup (Fin 2) K),
      (∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
        ∃ c : K, A.1 * g.1 = c • (g.1 * A.1)) →
      ∃ c : K, A.1 = c • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
    (∀ (q : ℕ), Nat.Prime q → 5 ≤ q →
      ∀ (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ×
        Matrix.SpecialLinearGroup (Fin 2) (ZMod q))),
        Function.Surjective ((MonoidHom.fst _ _).comp H.subtype) →
        Function.Surjective ((MonoidHom.snd _ _).comp H.subtype) →
        H ≠ ⊤ →
        ∃ σ : PSL2 (ZMod q) ≃* PSL2 (ZMod q),
          ∀ p ∈ H, σ (QuotientGroup.mk p.1) = QuotientGroup.mk p.2) := by
  refine ⟨?_, fun _ _ A => scalarCentralizer A, ?_⟩
  · intro G₁ G₂ _ _ H h₁ h₂
    have a : H.comap (MonoidHom.inl G₁ G₂) = H.goursatFst := by
      ext x; exact Subgroup.mem_goursatFst.symm
    have b : H.comap (MonoidHom.inr G₁ G₂) = H.goursatSnd := by
      ext x; exact Subgroup.mem_goursatSnd.symm
    dsimp only
    rw [a,b]
    have hF := Subgroup.normal_goursatFst (I := H) h₁
    have hS := Subgroup.normal_goursatSnd (I := H) h₂
    obtain ⟨e,_⟩ := Subgroup.goursat_surjective (I := H) h₁ h₂
    exact ⟨hF,hS,⟨e⟩⟩
  · intro q hq h5 H h₁ h₂ hH
    have : Fact q.Prime := ⟨hq⟩
    have hsmall (n : ℕ) (hn : 0 < n) (hnq : n < q) : (n : ZMod q) ≠ 0 :=
      fun h => (Nat.not_dvd_of_pos_of_lt hn hnq) ((ZMod.natCast_eq_zero_iff ..).mp h)
    have h2 : (2 : ZMod q) ≠ 0 := by simpa using hsmall 2 (by decide) (by omega)
    have hsq : (2 : ZMod q) ^ 2 ≠ 1 := by
      intro h
      apply hsmall 3 (by decide) (by omega)
      push_cast
      linear_combination h
    exact graphSL (K := ZMod q) 2 h2 hsq H h₁ h₂ hH

end AbSurfStrongTate
