import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedMatrix

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The Lie action of any pair at this seed is zero. -/
theorem lie_zero (M : Pair s) : M.action.D = 0 := by
  apply LinearMap.ext
  intro a
  have ha : a = 0 := Subtype.ext (matrix_zero a.val)
  simp [ha]

end BMSZ.AC.PacketDescent.Seed
