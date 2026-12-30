import CombUnipotent.LeviExtension.RegularOperator

/-! # The extended operator on a pure tensor evaluates the given vector family and retains the scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The extended operator on a pure tensor evaluates the given vector family and retains the scalar. -/
theorem regular_operator_apply (E : (G → W) →ₗ[ℂ] (Ω ⊗[ℂ] W))
    (T : G → U →ₗ[ℂ] W) (a : Ω) (u : U) :
    regularOperator E T (a ⊗ₜ[ℂ] u) = a • E (fun g ↦ T g u) := by
  rw [regularOperator, LinearMap.liftBaseChange_tmul]
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
