import CombUnipotent.LeviExtension.ParameterCompleteKernel
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Map the annihilator into the tensor-product annihilator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}
    {π : A →+* R} {δ : A →+* B}

/-- Map the annihilator into the tensor-product annihilator. -/
theorem chart_parameter_kernel [Algebra A B] : Ideal.map (algebraMap A B) (Module.annihilator A M) ≤ Module.annihilator B (B ⊗[A] M) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change algebraMap A B x ∈ Module.annihilator B (B ⊗[A] M)
  exact parameter_complete_kernel (B := B) (a := x) hx

end BMSZ.Theory.LeviExtension.Effective
