import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Moving a graph coefficient into the field -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- An action in the second factor becomes a scalar after extension over that algebra. -/
theorem graph_change_scalar {R A K : Type*} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Algebra A K] [IsScalarTower R A K]
    (F : K ⊗[R] M →ₗ[K] K ⊗[A] M)
    (hf : ∀ (c : K) (x : M), F (c ⊗ₜ[R] x) = c ⊗ₜ[A] x)
    (a : A) (c : K) (x : M) :
  F (c ⊗ₜ[R] (a • x)) = algebraMap A K a • F (c ⊗ₜ[R] x) := by
  rw [hf c (a • x), hf c x]
  rw [← TensorProduct.smul_tmul]
  rw [Algebra.smul_def a c]
  first
  | (rw [← TensorProduct.smul_tmul'] <;> simp only [smul_eq_mul] <;> rfl)
  | (rw [TensorProduct.smul_tmul'] <;> simp only [smul_eq_mul] <;> rfl)

end BMSZ.Orbit.Eigenflag
