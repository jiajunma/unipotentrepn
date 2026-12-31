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

/-- Full pair isomorphisms compose. -/
theorem same_trans (h : Same M N) (k : Same N P) : Same M P := by
  rcases h with ⟨e, he⟩
  rcases k with ⟨f, hf⟩
  refine ⟨e.trans f, ?_⟩
  simpa using HC.Respects.comp hf he

end BMSZ.AC.PacketDescent
