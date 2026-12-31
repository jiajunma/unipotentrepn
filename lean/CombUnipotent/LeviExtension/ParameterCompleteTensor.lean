import CombUnipotent.LeviExtension.ParameterRegularTransfer
import CombUnipotent.LeviExtension.ParameterDescentTransfer
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Base change preserves regularity of the descended scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Base change preserves regularity of the descended scalar. -/
theorem parameter_complete_tensor [Algebra A R] [Algebra R B] [Algebra A B]
    [IsScalarTower A R B] [Module.Flat R B]
    (hs : Function.Surjective (algebraMap A R))
    (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A M)
    (ha : ∀ x : M, a • x = 0 → x = 0) :
    ∀ x : B ⊗[R] (R ⊗[A] M), algebraMap R B (algebraMap A R a) • x = 0 → x = 0 := by
  exact parameter_regular_transfer (A := R) (B := B)
    (M := R ⊗[A] M) (a := algebraMap A R a)
    (parameter_descent_transfer hs hk ha)

end BMSZ.Theory.LeviExtension.Effective
