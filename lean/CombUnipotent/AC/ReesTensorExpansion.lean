import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Reconstruction of a polynomial section from its coefficients
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module TensorProduct
open scoped TensorProduct Classical

variable {k P : Type} [Field k] [CommRing P] [Algebra k P]
    {E : Type} [AddCommGroup E] [Module k E]

theorem tensor_expand {I : Type} (b : Basis I k P)
    (S : Submodule P (P ⊗[k] E))
    (x : P ⊗[k] E)
    (h : ∀ i, (1 : P) ⊗ₜ[k] (equivFinsuppOfBasisLeft b x i) ∈ S) :
  x ∈ S := by
  rw [← (equivFinsuppOfBasisLeft b).symm_apply_apply x,
    equivFinsuppOfBasisLeft_symm_apply]
  simp only [Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  simpa [TensorProduct.smul_tmul'] using S.smul_mem (b i) (h i)

end BMSZ.AC.Rees
