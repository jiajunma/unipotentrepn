import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Any endomorphism is the finite sum of its columns times the coordinate forms. -/
theorem matrix_lift_basis {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ U) (A : Module.End ℂ U) :
    ∑ i : ι, (e.coord i).smulRight (A (e i)) = A := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply]
  calc
    ∑ i, e.repr x i • A (e i) = ∑ i, A (e.repr x i • e i) := by
      simp only [map_smul]
    _ = A (∑ i, e.repr x i • e i) := by
      rw [map_sum]
    _ = A x := congrArg (fun y => A y) (e.sum_repr x)

end BMSZ.Counting.JInduction
