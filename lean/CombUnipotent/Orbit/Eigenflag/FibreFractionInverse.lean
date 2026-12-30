import Mathlib.RingTheory.Localization.BaseChange

/-! # Inverse image of a fraction -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- A denominator with nonzero image can be divided out after applying a linear map. -/
theorem fibre_fraction_inverse {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (C : Type*) [CommRing C] [Algebra A C] [Algebra C K] [IsScalarTower A C K]
    {N : Type*} [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]
    {V : Type*} [AddCommGroup V] [Module K V]
    (F : K ⊗[C] N →ₗ[K] V) (c : K) (a : A) (ha : algebraMap A K a ≠ 0)
    (y z : N) (hy : a • y = z)
    (hm : c ⊗ₜ[C] (a • y) = algebraMap A K a • (c ⊗ₜ[C] y)) :
  F (c ⊗ₜ[C] y) = (algebraMap A K a)⁻¹ • F (c ⊗ₜ[C] z) := by
  rw [← hy, hm, map_smul, inv_smul_smul₀ ha]

end BMSZ.Orbit.Eigenflag
