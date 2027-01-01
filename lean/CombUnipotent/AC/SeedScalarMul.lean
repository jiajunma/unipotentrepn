import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedMul
import CombUnipotent.AC.SeedScalar

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Multiplication of the scalar operators. -/
theorem scalar_mul (a : Label s) (g h : G) :
    scalar a (g * h) = scalar a g * scalar a h := by
  apply LinearMap.ext
  intro x
  change scalar a (g * h) x = scalar a g (scalar a h x)
  simp only [scalar_apply, label_mul]
  exact mul_assoc _ _ _

end BMSZ.AC.PacketDescent.Seed
