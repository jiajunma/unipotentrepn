import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedScalarOne
import CombUnipotent.AC.SeedScalarMul

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The compact operators assemble to a representation. -/
theorem exists_scalar_action (a : Label s) : ∃ k : G →* Module.End ℂ ℂ, ∀ g, k g = scalar a g := by
  refine ⟨{ toFun := scalar a, map_one' := scalar_one a, map_mul' := scalar_mul a }, ?_⟩
  intro g
  rfl

end BMSZ.AC.PacketDescent.Seed
