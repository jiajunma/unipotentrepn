import CombUnipotent.JInduction.JGenerateIsJ
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A first occurrence supplies both the map and the generated target. -/
theorem generated_isJ_exists [Finite G] [FiniteDimensional ℂ U] {I : Type} [Fintype I] (φ : H →* G) (ψ : G →* SignedPerm I) (A : Representation ℂ H U) (d : ℕ) (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (ha : A.IsIrreducible) (h : First (occurrence (ψ.comp φ) A) d) : ∃ f : A.IntertwiningMap (((poly I d).comp ψ).comp φ), f ≠ 0 ∧ IsJ φ ψ A (generated φ A ((poly I d).comp ψ) f).toRepresentation d := by
  have hd : finrank ℂ (A.IntertwiningMap (((poly I d).comp ψ).comp φ)) = 1 := h.at_degree
  have hpos : 0 < finrank ℂ (A.IntertwiningMap (((poly I d).comp ψ).comp φ)) := by
    rw [hd]
    exact Nat.zero_lt_one
  haveI : Nontrivial (A.IntertwiningMap (((poly I d).comp ψ).comp φ)) :=
    finrank_pos_iff.mp hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : A.IntertwiningMap (((poly I d).comp ψ).comp φ))
  exact ⟨f, hf, generated_isJ φ ψ A d hφ hψ ha h f hf⟩

end BMSZ.Counting.JInduction
