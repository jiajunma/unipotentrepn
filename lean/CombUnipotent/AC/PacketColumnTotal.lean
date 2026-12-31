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

/-- The PC5 signed weight identity uses the two row lengths before truncation. -/
theorem column_total_weight (p q m u v x y : ℤ) (j : ℕ) (hd : p + q = x + y + u + v) (hm : 2 * m - u - v = y - 1) (hj : x - y = 2 * (j : ℤ)) : (p - 2 * m + v) + (q - 2 * m + u) = 2 * ((j : ℤ) + 1) := by
  omega

end BMSZ.AC.PacketDescent
