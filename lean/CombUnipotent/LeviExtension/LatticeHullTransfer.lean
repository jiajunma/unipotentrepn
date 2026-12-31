import CombUnipotent.LeviExtension.LatticeHullPower
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # Localization transfers from a submodule to any larger submodule -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- Localization transfers from a submodule to any larger submodule. -/
theorem lattice_hull_transfer {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {P : Submodule A M} {t : A} (hl : IsLocalizedModule (Submonoid.powers t) P.subtype) {L : Submodule A M} (hPL : P ≤ L) : IsLocalizedModule (Submonoid.powers t) L.subtype := by
  refine { map_units := hl.map_units, surj := ?_, exists_of_eq := ?_ }
  · intro y
    obtain ⟨⟨x, s⟩, hx⟩ := hl.surj y
    refine ⟨(⟨x.1, hPL x.2⟩, s), ?_⟩
    exact hx
  · intro x₁ x₂ h
    have hx : x₁ = x₂ := Subtype.ext h
    refine ⟨1, ?_⟩
    simp [hx]

end BMSZ.Theory.LeviExtension.Effective
