import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Expansion after arbitrary extension to a field -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- A coordinate reconstruction identity on the original elements holds on the full base change. -/
theorem tensor_projector_expansion {R K : Type*} [CommRing R] [Field K] [Algebra R K] {A : Type*} [AddCommGroup A] [Module R A] {ι : Type*} [Fintype ι]
    (v : K ⊗[R] A →ₗ[K] (ι → K)) (b : ι → K ⊗[R] A)
    (h : ∀ x : A, (1 : K) ⊗ₜ[R] x = ∑ i, v (1 ⊗ₜ[R] x) i • b i)
    (z : K ⊗[R] A) :
  z = ∑ i, v z i • b i := by
  refine TensorProduct.inductionOn (motive := fun q ↦ q = ∑ i, v q i • b i) z ?_ ?_
  · intro k x
    have e : k ⊗ₜ[R] x = k • ((1 : K) ⊗ₜ[R] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    calc
      k ⊗ₜ[R] x = k • ((1 : K) ⊗ₜ[R] x) := e
      _ = k • (∑ i, v ((1 : K) ⊗ₜ[R] x) i • b i) :=
        congrArg (fun u : K ⊗[R] A => k • u) (h x)
      _ = ∑ i, v (k • ((1 : K) ⊗ₜ[R] x)) i • b i := by
        simp only [map_smul, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]
      _ = ∑ i, v (k ⊗ₜ[R] x) i • b i := by rw [← e]
  · intro u w hu hw
    rw [map_add]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hu, ← hw]

end BMSZ.Orbit.Eigenflag
