import CombUnipotent.JInduction.JSupportAll
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Uniform test after restriction through the ambient inclusion. -/
theorem matrix_lift_section_support [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι]
    (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G)
    (q : V →ₗ[ℂ] U) (i : Z →ₗ[ℂ] V) :
    (∀ T : U →ₗ[ℂ] Z, matrixLift S (T.comp (q.comp i)) ∈ (⨆ j : ι, leftColumnSpan (c j))) ↔
      ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → q (i z) = 0 := by
  exact matrix_lift_all_support_iff S hS c (q.comp i)

end BMSZ.Counting.JInduction
