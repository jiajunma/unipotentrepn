import CombUnipotent.LeviExtension.LiftGrading
import CombUnipotent.LeviExtension.DegreeAfterDeleting
import CombUnipotent.LeviExtension.ProjectionParameterZero
import CombUnipotent.LeviExtension.ProjectionParameterStep
import CombUnipotent.LeviExtension.ProjectionLargeSum
import CombUnipotent.LeviExtension.TensorLargeSum
import CombUnipotent.LeviExtension.TensorProjectionCommutes
import CombUnipotent.LeviExtension.TensorParameterZero
import CombUnipotent.LeviExtension.TensorParameterStep

/-! # The total degree on the polynomial family of compact sections -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module
open scoped TensorProduct

variable (Z : Type) [AddCommGroup Z] [Module ℂ Z]

/-- Projection on the polynomial factor. No basis of the space of sections is needed. -/
def tensor_projection (n : ℕ) : End ℂ (Plane ⊗[ℂ] Z) :=
  (MvPolynomial.homogeneousComponent (R := ℂ) (σ := Fin 2) n).rTensor Z

theorem tensor_projection_tmul (n : ℕ) (p : Plane) (z : Z) :
    tensor_projection Z n (p ⊗ₜ[ℂ] z) = MvPolynomial.homogeneousComponent n p ⊗ₜ[ℂ] z :=
  LinearMap.rTensor_tmul _ _ _ _

theorem tensor_projection_sum (w : Plane ⊗[ℂ] Z) :
    ∃ m, ∀ N : ℕ, m ≤ N → (∑ i ∈ Finset.range N, tensor_projection Z i w) = w :=
  tensor_large_sum _ (tensor_projection_tmul Z) projection_large_sum w

theorem tensor_projection_coefficient (A : End ℂ Z) (n : ℕ) (w : Plane ⊗[ℂ] Z) :
    tensor_projection Z n (A.lTensor Plane w) = A.lTensor Plane (tensor_projection Z n w) :=
  tensor_projection_commutes _ (tensor_projection_tmul Z) A n w

theorem tensor_projection_parameter (i : Fin 2) :
    Raises (tensor_projection Z) (fun w ↦ (MvPolynomial.X i : Plane) • w) := by
  refine ⟨tensor_parameter_zero _ (tensor_projection_tmul Z) i (projection_parameter_zero i), ?_⟩
  intro n
  exact tensor_parameter_step _ (tensor_projection_tmul Z) i n
    (fun p ↦ projection_parameter_step i p n (degree_after_deleting i))

end BMSZ.Theory.LeviExtension.CompactLift
