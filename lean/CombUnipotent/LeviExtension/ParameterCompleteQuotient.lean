import CombUnipotent.LeviExtension.ParameterDescentQuotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The quotient tensor product is B-linearly equivalent to the original base change -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- The quotient tensor product is B-linearly equivalent to the original base change. -/
theorem parameter_complete_quotient [Algebra A B]
    (hJ : J ≤ Module.annihilator B (B ⊗[A] M)) :
    Nonempty (((B ⧸ J) ⊗[A] M) ≃ₗ[B] (B ⊗[A] M)) := by
  obtain ⟨e⟩ := parameter_descent_quotient hJ
  exact ⟨((TensorProduct.AlgebraTensorModule.cancelBaseChange A B
    (B ⧸ J) (B ⧸ J) M).symm.restrictScalars B).trans e⟩

end BMSZ.Theory.LeviExtension.Effective
