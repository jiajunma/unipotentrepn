import CombUnipotent.JInduction.JRowSandwich
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- An endomorphism factorization gives a supported sum of lifted multipliers. -/
theorem matrix_lift_factor_sum_product [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (B : Module.End ℂ Z) (A : ι → Module.End ℂ Z) (hb : B = (∑ j : ι, (A j).comp (S.asAlgebraHom (c j)))) : matrixLift S B = (∑ j : ι, matrixLift S (A j) * c j) := by
  classical
  rw [hb, matrix_lift_sum S (fun j => (A j).comp (S.asAlgebraHom (c j)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Module.End.mul_eq_comp]
  simpa only [map_one, one_mul] using
    (matrix_lift_bimodule S (A j) 1 (c j)).symm

end BMSZ.Counting.JInduction
