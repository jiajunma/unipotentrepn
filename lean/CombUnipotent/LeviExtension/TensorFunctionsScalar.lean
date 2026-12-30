import CombUnipotent.LeviExtension.TensorFunctions

/-! # Multiplication by a regular scalar acts on the first tensor factor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Multiplication by a regular scalar acts on the first tensor factor. -/
theorem tensor_functions_scalar (a : A) (t : A ⊗[ℂ] U) :
    tensorFunctions A U (a • t) = a • tensorFunctions A U t := by
  induction t using TensorProduct.induction_on with
  | zero =>
      simp
  | tmul b u =>
      rw [TensorProduct.smul_tmul']
      funext g
      change (a.val g * b.val g) • u = a.val g • (b.val g • u)
      exact mul_smul _ _ _
  | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]

end BMSZ.Theory.LeviExtension.CompactBase
