import CombUnipotent.LeviExtension.RegularOperatorAction

/-! # Specialization respects composition of regular families of linear maps -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Specialization respects composition of regular families of linear maps. -/
theorem regular_operator_compose {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (χ : A →ₐ[ℂ] Ω) (T : G → W →ₗ[ℂ] Z) (S : G → U →ₗ[ℂ] W)
    (hT : ∀ w, (fun g ↦ T g w) ∈ regular A Z)
    (hS : ∀ u, (fun g ↦ S g u) ∈ regular A W) :
    regularOperator (regularPointMap χ Z) (fun g ↦ (T g).comp (S g)) =
      (regularOperator (regularPointMap χ Z) T).comp
        (regularOperator (regularPointMap χ W) S) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a u
  have h := congrArg (fun v ↦ a • v) (regular_operator_action χ T hT (hS u))
  simpa only [LinearMap.comp_apply, regular_operator_apply, map_smul] using h

end BMSZ.Theory.LeviExtension.CompactBase
