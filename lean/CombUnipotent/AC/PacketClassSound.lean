import CombUnipotent.AC.PacketForms

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open scoped ComplexConjugate
open Orbit Counting Quaternionic

variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {M N : Pair s}

/-- Full pair isomorphisms give equality of packet classes. -/
theorem class_sound (hm : Member I χ M) (hn : Member I χ N) (h : Same M N) :
    toClass I χ M hm = toClass I χ N hn := by
  unfold toClass
  exact Quot.sound h

end BMSZ.AC.PacketDescent
