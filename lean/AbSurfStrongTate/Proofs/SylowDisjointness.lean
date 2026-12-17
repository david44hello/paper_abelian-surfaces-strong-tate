-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AbSurfStrongTate.Defs.Core
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

public section
namespace AbSurfStrongTate
open Equiv Equiv.Perm Subgroup

private theorem sectionOfInjective {G T : Type*} [Group G] [Group T]
    (f : T →* G) (hf : Function.Injective f) : HasSection G T :=
  ⟨f.range, (MonoidHom.ofInjective hf).symm.toMonoidHom, (MonoidHom.ofInjective hf).symm.surjective⟩

private theorem killed {G T : Type*} [Group G] [Group T]
    [IsSimpleGroup T] (h : ¬HasSection G T) (f : T →* G) (t : T) : f t = 1 := by
  rcases (show f.ker.Normal from inferInstance).eq_bot_or_eq_top with he|he
  · exact (h (sectionOfInjective f ((MonoidHom.ker_eq_bot_iff f).mp he))).elim
  · exact MonoidHom.mem_ker.mp (he.ge (Subgroup.mem_top t))

private theorem signOnSylow {n : ℕ} (hn : 5 ≤ n) (H : Sylow 2 (Perm (Fin n))) :
    Function.Surjective (Perm.sign.comp H.toSubgroup.subtype) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h : ¬ H.toSubgroup ≤ alternatingGroup (Fin n) := by
    intro hle
    have hdiv := Subgroup.index_dvd_of_le hle
    rw [alternatingGroup.index_eq_two] at hdiv
    exact H.not_dvd_index hdiv
  obtain ⟨x,hx,hodd⟩ := Set.not_subset.mp h
  change x ∉ alternatingGroup (Fin n) at hodd
  rw [mem_alternatingGroup] at hodd
  intro u
  rcases Int.units_eq_one_or u with rfl|rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨⟨x,hx⟩,(Int.units_eq_one_or (Perm.sign x)).resolve_left hodd⟩

private theorem disjointSylow {n : ℕ} (hn : 5 ≤ n) (H : Sylow 2 (Perm (Fin n))) :
    H.toSubgroup.normalCore = ⊥ ∧ H.toSubgroup ≠ ⊤ := by
  have h5 : 5 ≤ Nat.card (Fin n) := by simpa using hn
  have : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup h5
  have : Group.IsPerfect (alternatingGroup (Fin n)) := ⟨commutator_alternatingGroup_eq_top h5⟩
  have hnle : ¬ alternatingGroup (Fin n) ≤ H.toSubgroup := by
    intro h
    have hh := H.isPGroup'.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
    exact Group.IsPerfect.not_isNilpotent _ hh.isNilpotent
  refine ⟨?_, fun ht => hnle (ht.ge.trans' le_top)⟩
  by_contra h
  exact hnle ((Perm.alternatingGroup_le_of_normal h5 ((Subgroup.nontrivial_iff_ne_bot _).mpr h)).trans
    H.toSubgroup.normalCore_le)

theorem sec_6_3_sylow2_disjointness_proved :
    (∀ (n : ℕ), 5 ≤ n → ∀ (H : Sylow 2 (Equiv.Perm (Fin n))),
      Odd H.toSubgroup.index ∧ 1 < H.toSubgroup.index ∧
      Subgroup.normalCore H.toSubgroup = ⊥ ∧
      Function.Surjective (Equiv.Perm.sign.comp H.toSubgroup.subtype)) ∧
    (∀ (m : ℕ) (n : Fin m → ℕ), (∀ i, 5 ≤ n i) →
      ∀ (H : ∀ i, Sylow 2 (Equiv.Perm (Fin (n i))))
        (Q : Type*) [Group Q] (π : (∀ i, Equiv.Perm (Fin (n i))) →* Q),
        Function.Surjective π →
        (∀ i, ¬ HasSection Q (alternatingGroup (Fin (n i)))) →
        (∀ i (σ : alternatingGroup (Fin (n i))), π (Pi.mulSingle i σ.1) = 1) ∧
        (∀ q : Q, ∃ h : ∀ i, Equiv.Perm (Fin (n i)),
          (∀ i, h i ∈ (H i).toSubgroup) ∧ π h = q)) := by
  constructor
  · intro n hn H
    have h := disjointSylow hn H
    refine ⟨?_, Subgroup.one_lt_index_of_ne_top h.2, h.1, signOnSylow hn H⟩
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact H.not_dvd_index
  · intro m n hn H Q _ π hπ hQ
    have hkill (i : Fin m) (σ : alternatingGroup (Fin (n i))) : π (Pi.mulSingle i σ.1) = 1 := by
      have : IsSimpleGroup (alternatingGroup (Fin (n i))) :=
        alternatingGroup.isSimpleGroup (by simpa using hn i)
      exact killed (hQ i) ((π.comp (MonoidHom.mulSingle _ i)).comp
        (alternatingGroup (Fin (n i))).subtype) σ
    refine ⟨hkill, ?_⟩
    intro q
    obtain ⟨x,rfl⟩ := hπ q
    choose y hy using fun i => signOnSylow (hn i) (H i) (Perm.sign (x i))
    let z := fun i => (y i).1
    refine ⟨z, fun i => (y i).2, ?_⟩
    rw [← div_eq_one, ← map_div, ← MonoidHom.mem_ker]
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    have hi : (z / x) i ∈ alternatingGroup (Fin (n i)) := by
      rw [mem_alternatingGroup, Pi.div_apply, map_div, div_eq_one]
      exact hy i
    exact MonoidHom.mem_ker.mpr (hkill i ⟨_, hi⟩)

end AbSurfStrongTate
