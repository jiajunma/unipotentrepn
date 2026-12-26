import CombUnipotent.CountingProof.WeylExchange
import CombUnipotent.CountingProof.WeylSimple
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module

/-! # The two summands on restriction to even signed permutations -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Perm I) V}
open LinearMap Representation

namespace Metric
variable [FiniteDimensional ℂ V] (M : Metric ρ)
  {a : ℂ} {F : model ρ ρ}

def part (a : ℂ) : Submodule ℂ (model ρ ρ) := Module.End.eigenspace M.exchange a

theorem mem_part : F ∈ M.part a ↔ M.exchange F = a • F := Module.End.mem_eigenspace_iff

theorem part_neg (ha : a ≠ 0) (h : F ∈ M.part a) (k : F ∈ M.part (-a)) : F = 0 := by
  by_contra hf
  have he := smul_left_injective ℂ hf ((M.mem_part.mp h).symm.trans (M.mem_part.mp k))
  exact ha (by linear_combination (1/2 : ℂ) * he)

theorem split : IsCompl (M.part 1) (M.part (-1)) := by
  constructor
  · exact Submodule.disjoint_def.mpr (fun _ ↦ M.part_neg one_ne_zero)
  · rw [codisjoint_iff]
    refine eq_top_iff.mpr fun F _ ↦ Submodule.mem_sup.mpr
      ⟨(2 : ℂ)⁻¹ • (F+M.exchange F),M.mem_part.mpr ?_,
       (2 : ℂ)⁻¹ • (F-M.exchange F),M.mem_part.mpr ?_,?_⟩
    · rw [map_smul,map_add,involutive,one_smul,add_comm]
    · rw [map_smul,map_sub,involutive]
      change (2 : ℂ)⁻¹ • (M.exchange F - F) = (-1:ℂ) • (2:ℂ)⁻¹ • (F - M.exchange F)
      module
    · rw [← smul_add,show F + M.exchange F + (F-M.exchange F) = (2:ℂ) • F by
        rw [two_smul]; abel,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

variable [Fintype I]

theorem part_action (h : F ∈ M.part a) (g : SignedPerm (Doubled I)) :
    action ρ ρ g F ∈ M.part (parity g * a) := by
  rw [mem_part,twist,M.mem_part.mp h,map_smul,mul_smul]

theorem part_even (h : F ∈ M.part a) {g : SignedPerm (Doubled I)}
    (hg : g ∈ even (Doubled I)) : action ρ ρ g F ∈ M.part a := by
  simpa only [mem_even.mp hg,one_mul] using M.part_action h g

theorem part_odd (h : F ∈ M.part a) {g : SignedPerm (Doubled I)}
    (hg : parity g = -1) : action ρ ρ g F ∈ M.part (-a) := by
  simpa only [hg,neg_one_mul] using M.part_action h g

def restricted (a : ℂ) : Subrepresentation ((action ρ ρ).comp (even (Doubled I)).subtype) where
  toSubmodule := M.part a
  apply_mem_toSubmodule g _ h := M.part_even h g.prop

theorem part_pos [ρ.IsIrreducible] : etaSpace ρ ρ ≤ M.part 1 := by
  intro F h
  rw [mem_part,one_smul]
  exact M.eta_fixed h

theorem multiplicity [ρ.IsIrreducible] :
    Module.finrank ℂ ↥(etaSpace ρ ρ ⊓ M.part 1 : Submodule ℂ (model ρ ρ)) = 1 ∧
    Module.finrank ℂ ↥(etaSpace ρ ρ ⊓ M.part (-1) : Submodule ℂ (model ρ ρ)) = 0 := by
  have hd := M.split.disjoint.mono_left M.part_pos
  rw [inf_eq_left.mpr M.part_pos,hd.eq_bot,finrank_bot]
  exact ⟨eta_one,rfl⟩

theorem pos_vector [ρ.IsIrreducible] : ∃ F ∈ M.part 1, F ≠ 0 := by
  have hn : etaSpace ρ ρ ≠ ⊥ := by
    intro he
    have h := eta_one (ρ := ρ)
    rw [he,finrank_bot] at h
    contradiction
  obtain ⟨F,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨F,M.part_pos hf,hn⟩

theorem odd_exists [Nonempty I] : ∃ g : SignedPerm (Doubled I), parity g = -1 := by
  classical
  obtain ⟨i⟩ : Nonempty I := inferInstance
  exact ⟨_,parity_flip (i,false)⟩

theorem neg_vector [Nonempty I] [ρ.IsIrreducible] : ∃ F ∈ M.part (-1), F ≠ 0 := by
  obtain ⟨g,hg⟩ := odd_exists (I := I)
  obtain ⟨F,hf,hn⟩ := M.pos_vector
  refine ⟨_,M.part_odd hf hg,fun h ↦ hn ?_⟩
  rw [← rep_cancel' (action ρ ρ) g F,h,map_zero]

end Metric
end BMSZ.Counting.Paired
