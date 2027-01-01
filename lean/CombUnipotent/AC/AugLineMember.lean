import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentMember
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineD
import CombUnipotent.AC.AugLineFinite
import CombUnipotent.AC.AugLineSimple
import CombUnipotent.AC.AugLineSector

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- Every tested character defines an actual member at the augmentation ideal. -/
theorem line_member (a : Label s χ) : Member (ideal Q) χ (line a) := by
  exact (member_iff (line a)).2 ⟨line_lie a, line_finite a, line_compact_simple a, line_sector a⟩

end BMSZ.AC.PacketDescent.Augmentation
