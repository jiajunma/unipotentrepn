import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexPartIdeal
import CombUnipotent.AC.MixedIndexPartSector
import CombUnipotent.AC.MixedIndexFirstMember

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical ComplexConjugate
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ} {L Ω : Type}

/-- A simple factor of the kernel lies in the same packet under the two finiteness tests. -/
theorem mixed_second_member (M : Pair s) (U : M.action.Parts) (W : (M.part U).action.Parts) (hi : I ≤ M.action.fibre.ann) (hc : Sector χ M) (hs : ((M.part U).factor W).action.Irreducible) (ha : Admissible ((M.part U).factor W)) (hg : Generated ((M.part U).factor W)) : Member I χ ((M.part U).factor W) := by
  exact mixed_first_member (M.part U) W
    (mixed_part_ideal M U hi) (mixed_part_sector M U hc) hs ha hg

end BMSZ.AC.PacketDescent
