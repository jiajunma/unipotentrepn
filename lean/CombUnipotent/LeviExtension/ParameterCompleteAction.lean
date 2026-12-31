import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Move the annihilating scalar onto the tensor factor and apply ha -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Move the annihilating scalar onto the tensor factor and apply ha. -/
theorem parameter_complete_action [Algebra A B] (ha : a ∈ Module.annihilator A M) (b : B) (m : M) :
    algebraMap A B a • (b ⊗ₜ[A] m) = (0 : B ⊗[A] M) := by
  have ham : a • m = 0 := Module.mem_annihilator.mp ha m
  rw [algebraMap_smul B a (b ⊗ₜ[A] m), ← TensorProduct.tmul_smul, ham]
  simp

end BMSZ.Theory.LeviExtension.Effective
