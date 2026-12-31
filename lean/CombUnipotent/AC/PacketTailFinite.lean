import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketColumnLabel
import CombUnipotent.AC.PacketColumnUnique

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

/-- The actual admissible columns form a finite type at every exponent. -/
theorem finite_tails (m : ℕ) (r : Bool) (u : Exponent) : Finite (Tails m r u) := by
  refine Finite.of_injective (fun t : Tails m r u =>
    (⟨tailClass t.val.val, tail_label_mem t⟩ : classes r u)) ?_
  intro t v h
  exact tail_label_injective (congrArg Subtype.val h)

end BMSZ.AC.PacketDescent
