import CombUnipotent.JInduction.JMatrixRankAction
import CombUnipotent.JInduction.JMatrixOrthogonal
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Rank-one annihilation of each inequivalent simple type. -/
theorem matrix_lift_rank_other [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U)
    (P : Representation ℂ H V) (hS : S.IsIrreducible) (hP : P.IsIrreducible)
    (hn : ¬ Nonempty (Representation.Equiv S P)) (φ : U →ₗ[ℂ] ℂ) (u : U) :
    P.asAlgebraHom (matrixLift S (φ.smulRight u)) = 0 := by
  ext v
  simp only [matrix_lift_rank_action,
    rectangularSum_inequivalent S P hS hP hn, LinearMap.zero_apply, smul_zero]

end BMSZ.Counting.JInduction
