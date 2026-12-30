import Mathlib.RingTheory.Localization.BaseChange

/-! # Extension through the middle algebra -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- Extending the scalar comparison takes the unit generator to the image under the module map. -/
theorem fibre_extension_tensor {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (M : Type*) [AddCommGroup M] [Module A M]
    (C : Type*) [CommRing C] [Algebra A C] [Algebra C K] [IsScalarTower A C K]
    {N : Type*} [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]
    (f : M →ₗ[A] N) (hf : IsBaseChange C f) (c : K) (x : M) :
  LinearEquiv.baseChange C K (C ⊗[A] M) N hf.equiv (c ⊗ₜ[C] ((1 : C) ⊗ₜ[A] x)) =
        c ⊗ₜ[C] f x := by
  rw [LinearEquiv.baseChange_tmul, IsBaseChange.equiv_tmul, one_smul]

end BMSZ.Orbit.Eigenflag
