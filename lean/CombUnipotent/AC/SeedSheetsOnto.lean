import CombUnipotent.AC.SeedSectors
import CombUnipotent.AC.SeedAlternate

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The Boolean choices exhaust the labels. -/
theorem sheets_onto : Function.Surjective (sheetLabel s) := by
  intro a
  rcases label_exhaustion (s := s) a with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

end BMSZ.AC.PacketDescent.Seed
