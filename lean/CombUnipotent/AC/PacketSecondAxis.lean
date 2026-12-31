import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open Orbit Counting Quaternionic SignatureCounts

/-- The balanced reduction sharpens the second exponent before counting. -/
theorem shift_second_excess (r : Bool) (q m u : ℤ) :
    q - 2 * m + (u - (if r then 1 else 0)) = q - 2 * m + u - (if r then 1 else 0) := by ring

end BMSZ.AC.PacketDescent
