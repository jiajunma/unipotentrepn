import CombUnipotent.CountingProof.WeylFibre
import CombUnipotent.JInduction.JMatrixInSpan
import CombUnipotent.JInduction.JMatrixExtend

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Left translates of the embedded source span all linear maps. -/
theorem action_matrix_orbit_span [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (a : U →ₗ[ℂ] Z) (ha : Function.Injective a) : Submodule.span ℂ (Set.range fun g => (S g).comp a) = ⊤ := by
  refine le_antisymm le_top ?_
  intro T _
  obtain ⟨X, hX⟩ := linear_extension_to_matrix a ha T
  rw [← hX]
  exact action_matrix_in_span S hS a X

end BMSZ.Counting.JInduction
