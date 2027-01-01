import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- An operator on the character line is multiplication. -/
theorem scalar_apply (φ : G →* ℂ) (g : G) (x : ℂ) : scalar φ g x = φ g * x := by
  change (algebraMap ℂ (Module.End ℂ ℂ) (φ g)) x = φ g * x
  rw [Algebra.algebraMap_eq_smul_one]
  simp [smul_eq_mul]

end BMSZ.AC.PacketDescent.Augmentation
