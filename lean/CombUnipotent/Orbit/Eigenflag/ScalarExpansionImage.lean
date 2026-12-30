import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Transferring the integral expansion -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- The expansion holds after any map killing the original kernel. -/
theorem scalar_expansion_image {R A M B ι : Type*} [CommRing R] [Fintype ι]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] M) (v : A →ₗ[R] B) (hk : ∀ y, v y = 0 → f y = 0)
    (d : R) (x : A) (c : ι → R) (b : ι → A)
    (h : v (d • x) = v (∑ i, c i • b i)) :
  d • f x = ∑ i, c i • f (b i) := by
  have hf := hk (d • x - ∑ i, c i • b i) (by rw [map_sub, sub_eq_zero]; exact h)
  rw [map_sub, sub_eq_zero, map_smul, map_sum] at hf
  simpa only [map_smul] using hf

end BMSZ.Orbit.Eigenflag
