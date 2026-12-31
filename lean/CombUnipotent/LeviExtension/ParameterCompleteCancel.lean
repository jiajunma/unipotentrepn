import CombUnipotent.LeviExtension.ParameterDescentEquiv
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Transport b-regularity along the inverse base-change equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Transport b-regularity along the inverse base-change equivalence. -/
theorem parameter_complete_cancel [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B] {b : B} (hb : ∀ x : B ⊗[R] (R ⊗[A] M), b • x = 0 → x = 0) : ∀ x : B ⊗[A] M, b • x = 0 → x = 0 := by
  exact parameter_descent_equiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A R B B M).symm hb

end BMSZ.Theory.LeviExtension.Effective
