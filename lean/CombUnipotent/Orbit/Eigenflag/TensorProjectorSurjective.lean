import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The lifted singletons span every tuple -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- A lift of each unit coordinate suffices even for the empty index. -/
theorem tensor_projector_surjective {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : M →ₗ[K] (ι → K)) (b : ι → M) (h : ∀ i, v (b i) = Pi.single i 1) :
  Function.Surjective v := by
  intro w
  refine ⟨∑ i, w i • b i, ?_⟩
  ext j
  simp only [map_sum, map_smul, h, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_apply, hi, Ne.symm hi]
  · simp

end BMSZ.Orbit.Eigenflag
