import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Reconstruction implies injectivity -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- The coefficient expansion determines the vector uniquely. -/
theorem tensor_projector_injective {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {ι : Type*} [Fintype ι]
    (v : M →ₗ[K] (ι → K)) (b : ι → M) (h : ∀ z, z = ∑ i, v z i • b i) :
  Function.Injective v := by
  intro x y hxy
  calc
    x = ∑ i, v x i • b i := h x
    _ = ∑ i, v y i • b i := by rw [hxy]
    _ = y := (h y).symm

end BMSZ.Orbit.Eigenflag
