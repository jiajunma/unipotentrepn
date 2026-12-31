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

/-- Full isomorphisms preserve the enveloping annihilator. -/
theorem ann_of_same (h : Same M N) : M.action.fibre.ann = N.action.fibre.ann := by
  rcases h with ⟨e, he⟩
  apply le_antisymm
  · intro a ha
    apply BMSZ.Theory.Annihilator.mem.mpr
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (he.enveloping a x).symm.trans
      ((congrArg e (BMSZ.Theory.Annihilator.mem.mp ha x)).trans (map_zero e))
  · intro a ha
    apply BMSZ.Theory.Annihilator.mem.mpr
    intro x
    apply e.injective
    exact (he.enveloping a x).trans
      ((BMSZ.Theory.Annihilator.mem.mp ha (e x)).trans (map_zero e).symm)

end BMSZ.AC.PacketDescent
