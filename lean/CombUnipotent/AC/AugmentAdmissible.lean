import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- A finite-dimensional pair has finite compact multiplicities. -/
theorem admissible_of_finite (M : Pair s) (hf : FiniteDimensional ℂ M.E) : Admissible M := by
  letI := hf
  intro W _ _ _ t
  infer_instance

end BMSZ.AC.PacketDescent.Augmentation
