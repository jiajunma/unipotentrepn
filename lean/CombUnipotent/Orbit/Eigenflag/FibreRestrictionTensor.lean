import Mathlib.RingTheory.Localization.BaseChange

/-! # Restriction through the middle algebra -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- The inverse comparison on the module map reinserts the unit of the intermediate algebra. -/
theorem fibre_restriction_tensor {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (M : Type*) [AddCommGroup M] [Module A M]
    (C : Type*) [CommRing C] [Algebra A C] [Algebra C K] [IsScalarTower A C K]
    {N : Type*} [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]
    (f : M →ₗ[A] N) (hf : IsBaseChange C f) (c : K) (x : M) :
  LinearEquiv.baseChange C K N (C ⊗[A] M) hf.equiv.symm (c ⊗ₜ[C] f x) =
        c ⊗ₜ[C] ((1 : C) ⊗ₜ[A] x) := by
  rw [LinearEquiv.baseChange_tmul, IsBaseChange.equiv_symm_apply]

end BMSZ.Orbit.Eigenflag
