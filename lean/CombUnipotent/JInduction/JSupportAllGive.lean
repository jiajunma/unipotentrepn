import CombUnipotent.JInduction.JSupportIff
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- A row map killing the common kernel suffices for all columns. -/
theorem matrix_lift_all_sufficient [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι]
    (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G)
    (b : Z →ₗ[ℂ] U)
    (hk : ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → b z = 0) :
    (∀ T : U →ₗ[ℂ] Z, matrixLift S (T.comp b) ∈ (⨆ j : ι, leftColumnSpan (c j))) := by
  intro T
  apply (matrix_lift_support_iff S hS c (T.comp b)).mpr
  intro z hz
  change T (b z) = 0
  rw [hk z hz, map_zero]

end BMSZ.Counting.JInduction
