import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Recovering elementary tensors in the quotient -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- The inverse sends every pure tensor to the class of the corresponding pure tensor. -/
theorem graph_recover_tensor {R A K : Type*} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Algebra A K] [IsScalarTower R A K]
    (L : Submodule K (K ⊗[R] M))
    (G : K ⊗[A] M →ₗ[K] ((K ⊗[R] M) ⧸ L))
    (hg : ∀ (c : K) (x : M), G (c ⊗ₜ[A] x) = c • L.mkQ (1 ⊗ₜ[R] x))
    (c : K) (x : M) :
  G (c ⊗ₜ[A] x) = L.mkQ (c ⊗ₜ[R] x) := by
  rw [hg, ← map_smul]
  first
  | rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | rw [← TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end BMSZ.Orbit.Eigenflag
