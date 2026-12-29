import CombUnipotent.Theory.JAMSOrbitOrder

/-! # The greatest proper ideal over the full invariant character -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart

theorem orbitIdeal_greatest {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) :
    IsGreatest {I : TwoSidedIdeal (f.U n) | AboveCharacter (orbitCharacter χ) I} (orbitIdeal
      (orbitCharacter χ)) := by
  obtain ⟨M, hM⟩ := fixed_greatest χ
  have he : {I : TwoSidedIdeal (f.U n) | AboveCharacter (orbitCharacter χ) I} =
      {I : TwoSidedIdeal (f.U n) | OverFixed χ I} :=
    Set.ext (above_orbit_character χ)
  rw [← he] at hM
  have hEq : orbitIdeal (orbitCharacter χ) = M :=
    greatest_of_above (orbitCharacter χ) hM
  rw [hEq]
  exact hM

theorem above_kernel {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {l : List ℤ} (hk :
    f.kernel n l = fixedKernel χ) :
    {I : TwoSidedIdeal (f.U n) | Over l I} = {I : TwoSidedIdeal (f.U n) | AboveCharacter
      (orbitCharacter χ) I} := by
  exact Set.ext fun I ↦ (over_fixed_iff χ hk I).trans (above_orbit_character χ I).symm

end BMSZ.Theory.Paper.JAMS.Family
