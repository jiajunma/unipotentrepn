import Mathlib.RingTheory.Localization.BaseChange

/-! # Evaluation away from the central fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- A field character with nonzero parameter extends to the localization. -/
theorem fibre_away_character {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (s : A) (hs : algebraMap A K s ≠ 0) (C : Type*) [CommRing C]
    [Algebra A C] [IsLocalization.Away s C] :
  ∃ ψ : C →+* K, ∀ a : A, ψ (algebraMap A C a) = algebraMap A K a := by
  have hg : IsUnit (algebraMap A K s) := isUnit_iff_ne_zero.mpr hs
  refine ⟨IsLocalization.Away.lift s (g := algebraMap A K) hg, ?_⟩
  intro a
  exact IsLocalization.Away.lift_eq s (g := algebraMap A K) hg a

end BMSZ.Orbit.Eigenflag
