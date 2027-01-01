import CombUnipotent.JInduction.JRowEnd
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The intrinsic lift as the sum of the supported columns. -/
theorem row_lift_factor_sum [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (q : V →ₗ[ℂ] U) (m : ι → V →ₗ[ℂ] ℂ) (u : ι → U) (hq : ∀ z, q z = ∑ j : ι, m j z • u j) (T : U →ₗ[ℂ] Z) (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) : matrixLift S (T.comp (q.comp i.toLinearMap)) = (∑ j : ι, rowLift S ((m j).comp i.toLinearMap) (T (u j))) := by
  simp only [column_endomorphism_sum q m u hq T S P i, matrix_lift_sum S, rowLift]

end BMSZ.Counting.JInduction
