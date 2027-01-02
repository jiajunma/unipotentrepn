import CombUnipotent.JInduction.JMatrixMultiplicity
import CombUnipotent.JInduction.JRankSimpleOnce
import CombUnipotent.JInduction.JRankIncludeNe
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The lift acts by the full prescribed matrix on this copy. -/
theorem rank_matrix_copy [Fintype G] [FiniteDimensional ℂ V] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ y, i y = y.val) (q : P.IntertwiningMap (rankColumn P v).toRepresentation) (hq : q.toLinearMap.comp i.toLinearMap = LinearMap.id) (B : Module.End ℂ (rankColumn P v).toSubmodule) : P.asAlgebraHom (matrixLift (rankColumn P v).toRepresentation B) = i.toLinearMap.comp (B.comp q.toLinearMap) := by
  have h := rank_column_simple_once P v ℓ hv hl c hc
  exact matrix_lift_multiplicity_one (rankColumn P v).toRepresentation P h.1 i
    (rank_column_include_ne P v hv i hi) h.2 q hq B

end BMSZ.Counting.JInduction
