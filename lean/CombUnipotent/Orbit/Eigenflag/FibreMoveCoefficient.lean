import Mathlib.RingTheory.Localization.BaseChange

/-! # The scalar action on a fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- A scalar from the affine ring acts through its value in the field on the localized fibre. -/
theorem fibre_move_coefficient {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (C : Type*) [CommRing C] [Algebra A C] [Algebra C K] [IsScalarTower A C K]
    {N : Type*} [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]
    (c : K) (a : A) (y : N) :
  c ⊗ₜ[C] (a • y) = algebraMap A K a • (c ⊗ₜ[C] y) := by
  rw [← IsScalarTower.algebraMap_smul C a y, ← TensorProduct.smul_tmul (algebraMap A C a),
    Algebra.smul_def (algebraMap A C a) c, ← IsScalarTower.algebraMap_apply A C K,
    TensorProduct.smul_tmul', smul_eq_mul]

end BMSZ.Orbit.Eigenflag
