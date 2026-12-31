import CombUnipotent.LeviExtension.ParameterCompleteAction
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Scalar annihilation extends to every element of the base-changed tensor product -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Scalar annihilation extends to every element of the base-changed tensor product. -/
theorem parameter_complete_kernel [Algebra A B]
    (ha : a ∈ Module.annihilator A M) :
    algebraMap A B a ∈ Module.annihilator B (B ⊗[A] M) := by
  refine Module.mem_annihilator.mpr fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
      rw [algebraMap_smul B a]
      simp [← TensorProduct.tmul_smul, Module.mem_annihilator.mp ha m]
  | add x y hx hy =>
      simp [smul_add, hx, hy]

end BMSZ.Theory.LeviExtension.Effective
