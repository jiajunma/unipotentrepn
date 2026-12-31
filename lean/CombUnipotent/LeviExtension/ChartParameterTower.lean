import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The given map compatibility gives the scalar tower -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}
    {π : A →+* R} {δ : A →+* B}

/-- The given map compatibility gives the scalar tower. -/
theorem chart_parameter_tower [Algebra R B]
    (hc : ∀ x, δ x = algebraMap R B (π x)) :
    letI : Algebra A R := π.toAlgebra;
    letI : Algebra A B := δ.toAlgebra;
    IsScalarTower A R B := by
  letI : Algebra A R := π.toAlgebra
  letI : Algebra A B := δ.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact hc x

end BMSZ.Theory.LeviExtension.Effective
