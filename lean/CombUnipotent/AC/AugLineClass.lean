import CombUnipotent.AC.AugLineMember
import CombUnipotent.AC.PacketForms

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The isomorphism class of the line in the specified sector. -/
def classOf (a : Label s χ) : PacketClass (ideal Q) χ s :=
  toClass (ideal Q) χ (line a) (line_member a)

end BMSZ.AC.PacketDescent.Augmentation
