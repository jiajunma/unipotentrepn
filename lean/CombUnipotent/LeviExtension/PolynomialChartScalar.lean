import CombUnipotent.LeviExtension.TotalCoordinateLocalization
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalCoefficient
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The localization lift extends γ -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {P A C D F Ω N : Type} [CommRing P] [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module D N]

/-- The localization lift extends γ. -/
theorem polynomial_chart_scalar (γ : A →+* D) (s : A) [IsLocalization.Away s C] (hγ : IsUnit (γ s)) :
    ∀ a : A, IsLocalization.Away.lift (S := C) (g := γ) s hγ (algebraMap A C a) = γ a := by
  intro a
  exact IsLocalization.Away.lift_eq (S := C) (g := γ) s hγ a

end BMSZ.Theory.LeviExtension.Effective
