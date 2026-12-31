import CombUnipotent.LeviExtension.ParameterDescentSurjective
import CombUnipotent.LeviExtension.ParameterDescentQuotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Parameter descent follows by tensoring the quotient-ring equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Parameter descent follows by tensoring the quotient-ring equivalence. -/
theorem parameter_descent_tensor [Algebra A R] (hs : Function.Surjective (algebraMap A R)) (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A M) : Nonempty ((R ⊗[A] M) ≃ₗ[A] M) := by
  obtain ⟨e⟩ := parameter_descent_surjective hs
  obtain ⟨q⟩ := parameter_descent_quotient hk
  exact ⟨(TensorProduct.congr e.symm (LinearEquiv.refl A M)).trans q⟩

end BMSZ.Theory.LeviExtension.Effective
