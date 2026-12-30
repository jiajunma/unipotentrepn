import CombUnipotent.LeviExtension.RegularOperatorIdentity
import CombUnipotent.LeviExtension.RegularOperatorCompose

/-! # A pointwise right inverse specializes to a right inverse over the field -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- A pointwise right inverse specializes to a right inverse over the field. -/
theorem regular_operator_inverse (χ : A →ₐ[ℂ] Ω) (T S : G → End ℂ U)
    (hT : ∀ u, (fun g ↦ T g u) ∈ regular A U)
    (hS : ∀ u, (fun g ↦ S g u) ∈ regular A U)
    (h : ∀ g u, T g (S g u) = u) :
    (regularOperator (regularPointMap χ U) T).comp
      (regularOperator (regularPointMap χ U) S) = LinearMap.id := by
  rw [← regular_operator_compose χ T S hT hS]
  have hcomp : (fun g ↦ (T g).comp (S g)) =
      (fun _ ↦ LinearMap.id : G → End ℂ U) := by
    funext g
    ext u
    exact h g u
  rw [hcomp]
  exact regular_operator_identity χ

end BMSZ.Theory.LeviExtension.CompactBase
