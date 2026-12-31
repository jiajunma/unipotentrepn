import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! # The zero-kernel condition implies injectivity of multiplication by a -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- The zero-kernel condition implies injectivity of multiplication by a. -/
theorem parameter_regular_injective (ha : ∀ x : M, a • x = 0 → x = 0) :
    Function.Injective (LinearMap.lsmul A M a) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  exact ha x hx

end BMSZ.Theory.LeviExtension.Effective
