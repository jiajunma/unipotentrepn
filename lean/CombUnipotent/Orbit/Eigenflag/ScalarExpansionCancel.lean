import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Cancel the common scalar in the slice -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- Scale each lifted vector by the inverse of the denominator in the field. -/
theorem scalar_expansion_cancel {R K : Type*} [CommRing R] [Field K] [Algebra R K] {M : Type*} [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower R K M] {ι : Type*} [Fintype ι]
    (d : R) (hd : algebraMap R K d ≠ 0) (x : M)
    (v : ι → R) (y : ι → M) (h : d • x = ∑ i, v i • y i) :
  x = ∑ i, algebraMap R K (v i) • ((algebraMap R K d)⁻¹ • y i) := by
  have h' := congrArg (fun z : M ↦ (algebraMap R K d)⁻¹ • z) h
  rw [← IsScalarTower.algebraMap_smul K d x, inv_smul_smul₀ hd, Finset.smul_sum] at h'
  refine h'.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [← IsScalarTower.algebraMap_smul K (v i) (y i)]
  exact smul_comm _ _ _

end BMSZ.Orbit.Eigenflag
