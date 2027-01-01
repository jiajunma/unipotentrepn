import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentFactor

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The action of an enveloping element on any vector. -/
theorem apply_of_zero (M : Pair s) (h : M.action.D = 0) (u : UniversalEnvelopingAlgebra ℂ (matrixLie Q)) (x : M.E) :
    M.action.fibre.d u x = epsilon Q u • x := by
  rw [factor M h]
  change (algebraMap ℂ (Module.End ℂ M.E) (epsilon Q u)) x = epsilon Q u • x
  rw [Algebra.algebraMap_eq_smul_one] <;> rfl

end BMSZ.AC.PacketDescent.Augmentation
