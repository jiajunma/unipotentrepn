import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketSimple
import CombUnipotent.AC.PacketAdmissible
import CombUnipotent.AC.PacketGenerated
import CombUnipotent.AC.PacketAnnihilator
import CombUnipotent.AC.PacketSector

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {M N P : Pair s}
variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}

/-- Packet membership is invariant under full pair isomorphism. -/
theorem member_of_same (h : Same M N) (hm : Member I χ M) : Member I χ N := by
  rcases hm with ⟨hs, ha, hg, hi, hc⟩
  refine ⟨simple_of_same h hs, admissible_of_same h ha,
    generated_of_same h hg, ?_, sector_of_same (χ := χ) h hc⟩
  rw [← ann_of_same h]
  exact hi

end BMSZ.AC.PacketDescent
