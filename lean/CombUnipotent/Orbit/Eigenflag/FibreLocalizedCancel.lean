import Mathlib.RingTheory.Localization.BaseChange

/-! # Cancellation on the localized module -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- Multiplying the fraction by its affine denominator recovers the numerator. -/
theorem fibre_localized_cancel {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {s : A} (f : M →ₗ[A] N)
    [IsLocalizedModule (Submonoid.powers s) f] (x : M) (u : Submonoid.powers s) :
  u.val • IsLocalizedModule.mk' f x u = f x := by
  exact IsLocalizedModule.mk'_cancel' f x u

end BMSZ.Orbit.Eigenflag
