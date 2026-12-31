import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTransitive
import CombUnipotent.AC.PacketSymmetric

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {L : Type} [Finite L] {f : L → Pair s}

/-- A pair can have at most one separated construction label. -/
theorem label_unique (hf : ∀ i j, Same (f i) (f j) → i = j) {M : Pair s} {i j : L} (hi : Same (f i) M) (hj : Same (f j) M) : i = j := by
  exact hf i j (same_trans hi (same_symm hj))

end BMSZ.AC.PacketDescent
