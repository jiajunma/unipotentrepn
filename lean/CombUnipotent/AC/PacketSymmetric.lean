import CombUnipotent.AC.PacketObjects

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {M N P : Pair s}

/-- A full pair isomorphism has an intertwining inverse. -/
theorem same_symm (h : Same M N) : Same N M := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, ⟨?_, ?_⟩⟩
  · intro g x
    apply e.injective
    simpa using (he.compact g (e.symm x)).symm
  · intro a x
    apply e.injective
    simpa using (he.lie a (e.symm x)).symm

end BMSZ.AC.PacketDescent
