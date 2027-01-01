import CombUnipotent.AC.AugLineAction

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The character acting on the complex line with zero Lie algebra action. -/
def line (a : Label s χ) : Pair s where
  E := ℂ
  action := Classical.choose (exists_line_action a)

end BMSZ.AC.PacketDescent.Augmentation
