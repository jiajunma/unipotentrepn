import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedFaithful

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Packet membership forces the prescribed ideal to vanish. -/
theorem ideal_eq_bot {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))} {χ : G → ℂ} (M : Pair s) (hm : Member I χ M) : I = ⊥ := by
  have hle := hm.2.2.2.1
  rw [ann_eq_bot M hm.1.1] at hle
  exact le_bot_iff.mp hle

end BMSZ.AC.PacketDescent.Seed
