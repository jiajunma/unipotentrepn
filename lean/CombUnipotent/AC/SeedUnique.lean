import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedPacketCharacter

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Two packet members in the same sector are isomorphic. -/
theorem packet_same {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))} {χ : G → ℂ} {M N : Pair s} (hm : Member I χ M) (hn : Member I χ N) : Same M N := by
  obtain ⟨a, ha, hMa⟩ := packet_character M hm
  obtain ⟨b, hb, hNb⟩ := packet_character N hn
  have hab : a = b := Subtype.ext (ha.trans hb.symm)
  subst b
  exact same_trans (same_symm hMa) hNb

end BMSZ.AC.PacketDescent.Seed
