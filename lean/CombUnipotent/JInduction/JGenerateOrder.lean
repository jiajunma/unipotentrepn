import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A nonzero vector separates the zero and whole subrepresentations. -/
theorem subrep_nontrivial_order (P : Representation ℂ G V) (hv : ∃ x : V, x ≠ 0) : Nontrivial (Subrepresentation P) := by
  obtain ⟨x, hx⟩ := hv
  refine ⟨⟨⊥, ⊤, ?_⟩⟩
  intro h
  have htop : x ∈ (⊤ : Subrepresentation P) := by
    change x ∈ (⊤ : Submodule ℂ V)
    exact Submodule.mem_top
  have hbot : x ∈ (⊥ : Subrepresentation P) := by
    rw [h]
    exact htop
  apply hx
  change x ∈ (⊥ : Submodule ℂ V) at hbot
  simpa using hbot

end BMSZ.Counting.JInduction
