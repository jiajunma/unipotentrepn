import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The explicit column section respects addition. -/
theorem supported_column_add [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z)
    (i : Z →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (T : U →ₗ[ℂ] Z) (X : U →ₗ[ℂ] Z) :
    supportedColumn S i q (T + X) = supportedColumn S i q T + supportedColumn S i q X := by
  unfold supportedColumn
  have hcomp : (T + X).comp (q.comp i) =
      T.comp (q.comp i) + X.comp (q.comp i) := by
    apply LinearMap.ext
    intro z
    simp
  rw [hcomp]
  apply matrix_lift_add S

end BMSZ.Counting.JInduction
