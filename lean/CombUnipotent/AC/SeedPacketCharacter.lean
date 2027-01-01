import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedClassification
import CombUnipotent.AC.SeedLineSector
import CombUnipotent.AC.SeedSectorUnique

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Identify the only possible line by the prescribed kernel. -/
theorem packet_character {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))} {χ : G → ℂ} (M : Pair s) (hm : Member I χ M) : ∃ a : Label s, a.val = χ ∧ Same (line a) M := by
  obtain ⟨a, ha, -⟩ := classification M hm.1
  have hsec : Sector a.val M := sector_of_same ha (line_sector a)
  have hχ : a.val = χ := sector_unique M hm.1.1 hsec hm.2.2.2.2
  exact ⟨a, hχ, ha⟩

end BMSZ.AC.PacketDescent.Seed
