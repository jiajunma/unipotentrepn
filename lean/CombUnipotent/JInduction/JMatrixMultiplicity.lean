import CombUnipotent.JInduction.JMatrixCopy
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The lift at a nonzero multiplicity-one occurrence. -/
theorem matrix_lift_multiplicity_one [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (P : Representation ℂ H V) (hS : S.IsIrreducible) (f : S.IntertwiningMap P) (hf : f ≠ 0) (h : finrank ℂ (S.IntertwiningMap P) = 1) (q : P.IntertwiningMap S) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (A : Module.End ℂ U) : P.asAlgebraHom (matrixLift S A) = f.toLinearMap.comp (A.comp q.toLinearMap) := by
  exact matrix_lift_copy S P hS f q hq ((finrank_eq_one_iff_of_ne_zero' f hf).mp h) A

end BMSZ.Counting.JInduction
