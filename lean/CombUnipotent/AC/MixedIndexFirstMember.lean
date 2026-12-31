import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexFactorIdeal
import CombUnipotent.AC.MixedIndexFactorSector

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

/-- Simple admissible finitely generated quotients stay in the prescribed block and sector. -/
theorem mixed_first_member (M : Pair s) (U : M.action.Parts)
    (hi : I ≤ M.action.fibre.ann) (hc : Sector χ M)
    (hs : (M.factor U).action.Irreducible) (ha : Admissible (M.factor U))
    (hg : Generated (M.factor U)) : Member I χ (M.factor U) := by
  exact ⟨hs, ha, hg, mixed_factor_ideal M U hi, mixed_factor_sector M U hc⟩

end BMSZ.AC.PacketDescent
