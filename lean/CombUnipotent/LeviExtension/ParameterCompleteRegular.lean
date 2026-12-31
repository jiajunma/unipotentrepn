import CombUnipotent.LeviExtension.ParameterCompleteQuotient
import CombUnipotent.LeviExtension.ParameterDescentEquiv
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Regularity of the scalar descends through the composite linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Regularity of the scalar descends through the composite linear equivalence. -/
theorem parameter_complete_regular [Algebra A B]
    (hJ : J ≤ Module.annihilator B (B ⊗[A] M))
    (h : ∀ x : B ⊗[A] M, algebraMap A B a • x = 0 → x = 0) :
    ∀ x : (B ⧸ J) ⊗[A] M, algebraMap A B a • x = 0 → x = 0 := by
  obtain ⟨e⟩ := parameter_descent_quotient hJ
  let f := TensorProduct.AlgebraTensorModule.cancelBaseChange A B (B ⧸ J) (B ⧸ J) M
  let u : ((B ⧸ J) ⊗[A] M) ≃ₗ[B] ((B ⧸ J) ⊗[B] (B ⊗[A] M)) :=
    f.symm.restrictScalars B
  let g : ((B ⧸ J) ⊗[A] M) ≃ₗ[B] (B ⊗[A] M) := u.trans e
  exact parameter_descent_equiv g h

end BMSZ.Theory.LeviExtension.Effective
