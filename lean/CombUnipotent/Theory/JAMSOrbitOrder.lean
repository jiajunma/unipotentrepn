import CombUnipotent.Theory.JAMSOrbitCharacter

/-! # Proper stable ideals over the character of the fixed algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart

theorem above_orbit_character {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) (I :
    TwoSidedIdeal (f.U n)) :
    AboveCharacter (orbitCharacter χ) I ↔ OverFixed χ I := by
  constructor
  · rintro ⟨hne, hk, hstab⟩
    refine ⟨hne, ?_, hstab⟩
    intro u hu
    obtain ⟨z, hzu, hz⟩ := (fixedKernel_restriction χ u).mp hu
    rw [← hzu]
    exact hk z hz
  · rintro ⟨hne, hk, hstab⟩
    refine ⟨hne, ?_, hstab⟩
    intro z hz
    exact hk ((fixedKernel_restriction χ z.val).mpr ⟨z, rfl, hz⟩)

theorem greatest_of_above {f : Family} {n : ℕ} (η : f.invariants n →ₐ[ℂ] ℂ) {I : TwoSidedIdeal (f.U
    n)} (h : IsGreatest {J | AboveCharacter η J} I) :
    orbitIdeal η = I := by
  unfold orbitIdeal
  exact le_antisymm (sSup_le fun J hJ ↦ h.2 hJ) (le_sSup h.1)

end BMSZ.Theory.Paper.JAMS.Family
