import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentBound
import CombUnipotent.AC.AugmentFinite
import CombUnipotent.AC.AugmentSimple
import CombUnipotent.AC.AugmentAdmissible
import CombUnipotent.AC.AugmentGenerated

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The augmentation packet on the entire compact group. -/
theorem member_iff {χ : G → ℂ} (M : Pair s) :
    Member (ideal Q) χ M ↔ M.action.D = 0 ∧ FiniteDimensional ℂ M.E ∧
      CompactSimple M ∧ Sector χ M := by
  constructor
  · intro h
    rcases h with ⟨hir, _had, hgen, hideal, hsec⟩
    have hz : M.action.D = 0 := (ideal_le_iff M).mp hideal
    have hfin : FiniteDimensional ℂ M.E := finite_of_generated M hz hgen
    have hcs : CompactSimple M := (irreducible_iff M hz).mp hir
    exact ⟨hz, hfin, hcs, hsec⟩
  · intro h
    rcases h with ⟨hz, hfin, hcs, hsec⟩
    have hir : M.action.Irreducible := (irreducible_iff M hz).mpr hcs
    exact ⟨hir, admissible_of_finite M hfin, generated_of_finite M hfin,
      (ideal_le_iff M).mpr hz, hsec⟩

end BMSZ.AC.PacketDescent.Augmentation
