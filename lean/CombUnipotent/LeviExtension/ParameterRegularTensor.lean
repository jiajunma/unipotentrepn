import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! # Scalar multiplication commutes with tensoring the scalar endomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Scalar multiplication commutes with tensoring the scalar endomorphism. -/
theorem parameter_regular_tensor [Algebra A B] (x : B ⊗[A] M) :
    (LinearMap.lsmul A M a).lTensor B x = algebraMap A B a • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
      rw [LinearMap.lTensor_tmul]
      change b ⊗ₜ[A] (a • m) = _
      rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]
  | add x y hx hy =>
      rw [map_add, hx, hy, smul_add]

end BMSZ.Theory.LeviExtension.Effective
