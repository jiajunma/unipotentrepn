import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Identify the linear-map kernel quotient with the ideal-kernel quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Identify the linear-map kernel quotient with the ideal-kernel quotient. -/
theorem parameter_descent_surjective [Algebra A R]
    (hs : Function.Surjective (algebraMap A R)) :
    Nonempty ((A ⧸ RingHom.ker (algebraMap A R)) ≃ₗ[A] R) := by
  exact ⟨LinearMap.quotKerEquivOfSurjective (Algebra.linearMap A R) hs⟩

end BMSZ.Theory.LeviExtension.Effective
