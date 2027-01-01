import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedUnique

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The full packet has at most one isomorphism class per specified sector. -/
theorem packet_subsingleton (I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (χ : G → ℂ) : Subsingleton (PacketClass I χ s) := by
  constructor
  intro a b
  obtain ⟨M, hM, hMa⟩ := class_representative (I := I) (χ := χ) (s := s) a
  obtain ⟨N, hN, hNb⟩ := class_representative (I := I) (χ := χ) (s := s) b
  rw [← hMa, ← hNb]
  exact class_sound (I := I) (χ := χ) (s := s) hM hN
    (packet_same (I := I) (χ := χ) (s := s) hM hN)

end BMSZ.AC.PacketDescent.Seed
