import CombUnipotent.CountingProof.WeylFibre

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every endomorphism applied to a map belongs to the group orbit span. -/
theorem action_matrix_in_span [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (a : U →ₗ[ℂ] Z) (X : Module.End ℂ Z) : X.comp a ∈ Submodule.span ℂ (Set.range fun g => (S g).comp a) := by
  letI := hS
  refine BMSZ.Counting.Paired.end_induction S
    (P := fun T : Module.End ℂ Z =>
      T.comp a ∈ Submodule.span ℂ (Set.range fun g => (S g).comp a)) ?_ ?_ ?_ X
  · intro g
    exact Submodule.subset_span ⟨g, rfl⟩
  · intro T U hT hU
    rw [LinearMap.add_comp]
    exact Submodule.add_mem _ hT hU
  · intro c T hT
    rw [LinearMap.smul_comp]
    exact Submodule.smul_mem _ c hT

end BMSZ.Counting.JInduction
