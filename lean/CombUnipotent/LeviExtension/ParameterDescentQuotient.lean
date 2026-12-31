import CombUnipotent.LeviExtension.ParameterDescentZero
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Descending scalars to A ⧸ I is the identity when I annihilates M -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Descending scalars to A ⧸ I is the identity when I annihilates M. -/
theorem parameter_descent_quotient (h : I ≤ Module.annihilator A M) : Nonempty (((A ⧸ I) ⊗[A] M) ≃ₗ[A] M) := by
  have hsmul : I • (⊤ : Submodule A M) = ⊥ := by
    apply bot_unique
    refine Submodule.smul_le.mpr ?_
    intro r hr x hx
    change r • x = 0
    exact Module.mem_annihilator.mp (h hr) x
  exact ⟨(TensorProduct.quotTensorEquivQuotSMul M I).trans
    (Submodule.quotEquivOfEqBot (I • (⊤ : Submodule A M)) hsmul)⟩

end BMSZ.Theory.LeviExtension.Effective
