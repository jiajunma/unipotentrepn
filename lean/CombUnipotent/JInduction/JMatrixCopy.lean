import CombUnipotent.JInduction.JMatrixColumn
import CombUnipotent.JInduction.JMatrixRankCopy
import CombUnipotent.JInduction.JMatrixBasis
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The subgroup element acts through the inclusion and retraction. -/
theorem matrix_lift_copy [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (P : Representation ℂ H V) (hS : S.IsIrreducible) (f : S.IntertwiningMap P) (q : P.IntertwiningMap S) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (hm : ∀ F : S.IntertwiningMap P, ∃ c : ℂ, c • f = F) (A : Module.End ℂ U) : P.asAlgebraHom (matrixLift S A) = f.toLinearMap.comp (A.comp q.toLinearMap) := by
  classical
  apply LinearMap.ext
  intro v
  let e := Module.finBasis ℂ U
  calc
    P.asAlgebraHom (matrixLift S A) v =
        ∑ i, P.asAlgebraHom
          (matrixLift S ((e.coord i).smulRight (A (e i)))) v := by
      rw [matrix_lift_column_action S P e A, LinearMap.sum_apply]
    _ = ∑ i, f (e.coord i (q v) • A (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact matrix_lift_rank_copy S P hS f q hq hm
        (e.coord i) (A (e i)) v
    _ = f (A (q v)) := by
      have h := congrArg (fun B : Module.End ℂ U => f (B (q v)))
        (matrix_lift_basis e A)
      simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum] using h
    _ = (f.toLinearMap.comp (A.comp q.toLinearMap)) v := by
      rfl

end BMSZ.Counting.JInduction
