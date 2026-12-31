import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketFibreEmbedding
import CombUnipotent.AC.PacketReconstruct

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

variable {T A B : Type} [Finite T] [Finite A] [Finite B]

/-- The counting argument preserves the intermediate label in each fibre. -/
theorem embed_via_columns (m : ℕ) (r : Bool) (a b : ℤ) (h : Nat.card A ≤ capacity m r a b) (hc : 0 ≤ a → 0 ≤ b → Nonempty ((Tails m r (a.toNat, b.toNat) × Bool) ↪ B)) : Nonempty (A ↪ B) := by
  exact embedding_of_nat_card_le (h.trans (reconstruction_bound m r hc))

end BMSZ.AC.PacketDescent
