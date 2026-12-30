import CombUnipotent.LeviExtension.RegularPointMap

/-! # Evaluation of a regular function with values in an extended vector space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- Evaluation of a regular function with values in an extended vector space. -/
def regularOmegaPoint (χ : A →ₐ[ℂ] Ω) (Z : Type) [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z] : (G → Z) →ₗ[ℂ] Z :=
  (((LinearMap.id : Z →ₗ[ℂ] Z).liftBaseChange Ω).restrictScalars ℂ).comp
    (regularPointMap χ Z)

end BMSZ.Theory.LeviExtension.CompactBase
