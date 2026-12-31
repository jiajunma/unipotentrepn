import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Descent of a-torsion freeness along a linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Descent of a-torsion freeness along a linear equivalence -/
theorem parameter_descent_equiv {L : Type} [AddCommGroup L] [Module A L] (e : L ≃ₗ[A] M) (ha : ∀ x : M, a • x = 0 → x = 0) : ∀ x : L, a • x = 0 → x = 0 := by
  intro x hx
  apply e.injective
  rw [map_zero]
  apply ha
  rw [← map_smul, hx, map_zero]

end BMSZ.Theory.LeviExtension.Effective
