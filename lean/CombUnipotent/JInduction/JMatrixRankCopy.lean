import CombUnipotent.JInduction.JMatrixRankAction
import CombUnipotent.JInduction.JMatrixProjection
import CombUnipotent.JInduction.JMatrixAverage
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Rank-one action on a multiplicity-one copy. -/
theorem matrix_lift_rank_copy [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (P : Representation ℂ H V) (hS : S.IsIrreducible) (f : S.IntertwiningMap P) (q : P.IntertwiningMap S) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (hm : ∀ F : S.IntertwiningMap P, ∃ c : ℂ, c • f = F) (φ : U →ₗ[ℂ] ℂ) (u : U) (v : V) : P.asAlgebraHom (matrixLift S (φ.smulRight u)) v = f (φ (q v) • u) := by
  have hcomp : q.toLinearMap.comp (φ.smulRight v) = φ.smulRight (q v) := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply]
    exact map_smul q.toLinearMap (φ x) v
  have havg :
      ((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) •
          rectangularSum S S (φ.smulRight (q v)) u = φ (q v) • u := by
    have h := DFunLike.congr_fun
      (matrix_lift_average S hS (φ.smulRight (q v))) u
    simpa only [LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.trace_smulRight] using h
  rw [matrix_lift_rank_action S P φ u v,
    rectangularSum_projection S P f q hq hm (φ.smulRight v), hcomp]
  simp only [LinearMap.comp_apply]
  change ((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) •
      f.toLinearMap (rectangularSum S S (φ.smulRight (q v)) u) =
    f.toLinearMap (φ (q v) • u)
  rw [← map_smul f.toLinearMap, havg]

end BMSZ.Counting.JInduction
