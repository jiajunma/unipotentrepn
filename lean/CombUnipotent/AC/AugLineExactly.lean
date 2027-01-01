import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineExhaust
import CombUnipotent.AC.AugLineSame

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The isomorphism class of a commuting member determines its label uniquely. -/
theorem unique_label (M : Pair s) (hm : Member (ideal Q) χ M) (hc : Commuting M) : ∃! a : Label s χ, Same (line a) M := by
  obtain ⟨a, ha⟩ := exists_label M hm hc
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact (line_same_iff b a).mp (same_trans hb (same_symm ha))

end BMSZ.AC.PacketDescent.Augmentation
