import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedClassification
import CombUnipotent.AC.SeedLineMember

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- A simple seed is automatically admissible and finitely generated. -/
theorem automatic (M : Pair s) (hm : M.action.Irreducible) : Admissible M ∧ Generated M := by
  obtain ⟨a, ha, -⟩ := classification M hm
  have h := member_of_same ha (line_member a)
  exact ⟨h.2.1, h.2.2.1⟩

end BMSZ.AC.PacketDescent.Seed
