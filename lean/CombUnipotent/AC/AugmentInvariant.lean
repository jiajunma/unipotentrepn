import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Submodule invariance reduces to compact stability. -/
theorem invariant_iff (M : Pair s) (hz : M.action.D = 0) (U : Submodule ℂ M.E) : M.action.Invariant U ↔ M.action.Stable U := by
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    intro a x hx
    simp [hz]

end BMSZ.AC.PacketDescent.Augmentation
