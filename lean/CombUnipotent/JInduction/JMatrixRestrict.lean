import CombUnipotent.CountingProof.WeylFibre
import CombUnipotent.JInduction.JMatrixWhole
import CombUnipotent.JInduction.JMatrixExtend

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The action matrices on the embedded source give every linear map. -/
theorem action_matrix_restriction [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (a : U →ₗ[ℂ] Z) (ha : Function.Injective a) (T : U →ₗ[ℂ] Z) : ∃ r : MonoidAlgebra ℂ G, (S.asAlgebraHom r).comp a = T := by
  obtain ⟨X, hX⟩ := linear_extension_to_matrix a ha T
  obtain ⟨r, hr⟩ := action_matrix_surjective S hS X
  refine ⟨r, ?_⟩
  rw [hr]
  exact hX

end BMSZ.Counting.JInduction
