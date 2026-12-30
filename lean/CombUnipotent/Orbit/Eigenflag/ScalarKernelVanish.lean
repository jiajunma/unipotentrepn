import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Torsion invisible over the scalar field -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- An element killed by a scalar power has zero image when the scalar is invertible. -/
theorem scalar_kernel_vanish {R K : Type*} [CommRing R] [Field K] [Algebra R K] {A : Type*} [AddCommGroup A] [Module R A] {M : Type*} [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower R K M]
    (s : R) (hs : algebraMap R K s ≠ 0) (f : A →ₗ[R] M) (x : A)
    (h : ∃ n : ℕ, s ^ n • x = 0) :
  f x = 0 := by
  obtain ⟨n, hn⟩ := h
  have h1 : f (s ^ n • x) = f 0 := congrArg f hn
  rw [map_smul, map_zero] at h1
  rw [← IsScalarTower.algebraMap_smul K, map_pow] at h1
  exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero n hs)

end BMSZ.Orbit.Eigenflag
