import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Coordinate lifts in the punctured family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- Divide a lifted coordinate by the common denominator over the field. -/
theorem scaled_single_image {R K : Type*} [CommRing R] [Field K] [Algebra R K] {ι : Type*} [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [Module K M]
    (d : R) (hd : algebraMap R K d ≠ 0)
    (v : M →ₗ[K] (ι → K)) (x : M) (i : ι)
    (h : ∀ j, v x j = algebraMap R K ((d • (Pi.single i 1 : ι → R)) j)) :
  v ((algebraMap R K d)⁻¹ • x) = Pi.single i 1 := by
  rw [map_smul]
  funext j
  by_cases e : j = i
  · subst j
    rw [Pi.smul_apply, h i]
    simp [Pi.single_apply, smul_eq_mul, inv_mul_cancel₀ hd]
  · rw [Pi.smul_apply, h j]
    simp [Pi.single_apply, e, Ne.symm e]

end BMSZ.Orbit.Eigenflag
