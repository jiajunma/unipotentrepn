import CombUnipotent.LeviExtension.TensorFunctions

/-! # Extending an operator family by evaluation of its vector values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluate on each fixed complex vector first and extend by the
universal property of scalar extension. -/
def regularOperator (E : (G → W) →ₗ[ℂ] (Ω ⊗[ℂ] W)) (T : G → U →ₗ[ℂ] W) :
    Ω ⊗[ℂ] U →ₗ[Ω] Ω ⊗[ℂ] W :=
  (E.comp (LinearMap.pi T)).liftBaseChange Ω

end BMSZ.Theory.LeviExtension.CompactBase
