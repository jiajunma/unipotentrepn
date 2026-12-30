import Mathlib.RingTheory.Localization.BaseChange

/-! # Denominators on a punctured graph -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- Every power of the parameter evaluates to a nonzero scalar. -/
theorem fibre_away_denominator {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    {s : A} (hs : algebraMap A K s ≠ 0) (u : Submonoid.powers s) :
  algebraMap A K u.val ≠ 0 := by
  obtain ⟨n, hn⟩ := u.property
  rw [← hn, map_pow]
  exact pow_ne_zero n hs

end BMSZ.Orbit.Eigenflag
