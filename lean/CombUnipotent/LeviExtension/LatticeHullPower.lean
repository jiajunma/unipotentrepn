import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # Clear the localization denominator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- Clear the localization denominator. -/
theorem lattice_hull_power {A M : Type} [CommRing A] [AddCommGroup M]
    [Module A M] {P : Submodule A M} {t : A}
    (hl : IsLocalizedModule (Submonoid.powers t) P.subtype) :
    ∀ x : M, ∃ n : ℕ, t ^ n • x ∈ P := by
  intro x
  obtain ⟨⟨y, s⟩, h⟩ := hl.surj x
  change s.val • x = y.val at h
  obtain ⟨n, hn⟩ := s.property
  change t ^ n = s.val at hn
  use n
  rw [hn, h]
  exact y.property

end BMSZ.Theory.LeviExtension.Effective
