import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Augmentation vanishes on each Lie generator. -/
theorem epsilon_generator (X : matrixLie Q) :
    epsilon Q (UniversalEnvelopingAlgebra.ι ℂ X) = 0 := by
  unfold epsilon
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

end BMSZ.AC.PacketDescent.Augmentation
