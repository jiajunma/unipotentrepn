import CombUnipotent.JInduction.JSupportProduct
import CombUnipotent.JInduction.JDoubleSeparate
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The canonical lift is a sum of products through the right translates. -/
theorem rank_matrix_expression [Fintype G] [FiniteDimensional ℂ V] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (B : Module.End ℂ (rankColumn P v).toSubmodule) : ∃ F : G → Module.End ℂ (rankColumn P v).toSubmodule, matrixLift (rankColumn P v).toRepresentation B = ∑ h : G, matrixLift (rankColumn P v).toRepresentation (F h) * (c * MonoidAlgebra.single h 1) := by
  refine matrix_lift_kernel_expression (S := (rankColumn P v).toRepresentation)
    (fun h : G => c * MonoidAlgebra.single h 1) B ?_
  intro z hz
  have hz0 : z = 0 := rank_right_separate P v ℓ hv hl c hc z hz
  rw [hz0]
  exact map_zero B

end BMSZ.Counting.JInduction
