import CombUnipotent.JInduction.JRowPull
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Both translation actions on the actual group algebra section. -/
theorem supported_matrix_translation [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (φ : H →* G) (A : Representation ℂ H U) (q : V →ₗ[ℂ] U) (he : ∀ h : H, ∀ y : V, q (P (φ h) y) = A h (q y)) (T : U →ₗ[ℂ] Z) (k : G) (h : H) : MonoidAlgebra.single k (1 : ℂ) * (matrixLift S (T.comp (q.comp i.toLinearMap)) * MonoidAlgebra.single (φ h⁻¹) (1 : ℂ)) = matrixLift S (((S k).comp (T.comp (A h⁻¹))).comp (q.comp i.toLinearMap)) := by
  rw [matrix_lift_right,
    column_section_right_factor S P i φ A q he T h⁻¹, matrix_lift_left]
  exact congrArg (matrixLift S) (by ext x; rfl)

end BMSZ.Counting.JInduction
