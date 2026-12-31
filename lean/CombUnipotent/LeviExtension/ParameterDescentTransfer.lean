import CombUnipotent.LeviExtension.ParameterDescentTensor
import CombUnipotent.LeviExtension.ParameterDescentEquiv
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Transfer a-regularity from M to the tensor product over R -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Transfer a-regularity from M to the tensor product over R. -/
theorem parameter_descent_transfer [Algebra A R]
    (hs : Function.Surjective (algebraMap A R))
    (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A M)
    (ha : ∀ x : M, a • x = 0 → x = 0) :
    ∀ x : R ⊗[A] M, algebraMap A R a • x = 0 → x = 0 := by
  obtain ⟨e⟩ := parameter_descent_tensor hs hk
  have hr := parameter_descent_equiv e ha
  intro x hx
  apply hr x
  rw [← algebraMap_smul R a x]
  exact hx

end BMSZ.Theory.LeviExtension.Effective
