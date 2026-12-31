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

/-- Every simple class has an actual member as representative. -/
theorem class_representative (u : PacketClass I χ s) :
    ∃ (M : Pair s) (h : Member I χ M), toClass I χ M h = u := by
  refine Quot.inductionOn u ?_
  rintro ⟨M, h⟩
  exact ⟨M, h, rfl⟩

end BMSZ.AC.PacketDescent
