import CombUnipotent.JInduction.JMatrixRatio
import CombUnipotent.JInduction.JMatrixCancel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The normalized sum of conjugates on a simple type. -/
theorem matrix_lift_average [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (hS : S.IsIrreducible) (A : Module.End ℂ U) : ((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) • (rectangularSum S S A) = (LinearMap.trace ℂ U A) • (LinearMap.id : Module.End ℂ U) := by
  rcases subsingleton_or_nontrivial U with h | h
  · letI := h
    ext x
    exact Subsingleton.elim _ _
  · letI := h
    have hn : (finrank ℂ U : ℂ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos : 0 < finrank ℂ U).ne'
    have hd : (Fintype.card H : ℂ) ≠ 0 := subgroup_order_ne_zero H
    rw [rectangularSum_ratio S hS A, smul_smul,
      matrix_lift_scalar_cancel (finrank ℂ U : ℂ) (Fintype.card H : ℂ)
        (LinearMap.trace ℂ U A) hn hd]

end BMSZ.Counting.JInduction
