import CombUnipotent.LeviExtension.TensorFunctions

/-! # Applying a fixed linear map to each value acts on the second tensor factor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Applying a fixed linear map to each value acts on the second tensor factor. -/
theorem tensor_functions_post (L : U →ₗ[ℂ] W) (t : A ⊗[ℂ] U) :
    tensorFunctions A W (L.lTensor A t) = fun g ↦ L (tensorFunctions A U t g) := by
  induction t with
  | tmul a u =>
    rw [LinearMap.lTensor_tmul]
    funext g
    change a.val g • L u = L (a.val g • u)
    rw [map_smul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    funext g
    exact (map_add L _ _).symm

end BMSZ.Theory.LeviExtension.CompactBase
