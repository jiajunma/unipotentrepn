import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The character line is finite dimensional. -/
theorem line_finite (a : Label s χ) : FiniteDimensional ℂ (line a).E := by
  change FiniteDimensional ℂ ℂ
  infer_instance

end BMSZ.AC.PacketDescent.Augmentation
