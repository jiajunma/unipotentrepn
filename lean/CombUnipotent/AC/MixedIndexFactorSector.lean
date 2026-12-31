import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive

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

/-- Every element of the covering kernel acts by the same scalar on a quotient. -/
theorem mixed_factor_sector (M : Pair s) (U : M.action.Parts) (hc : Sector χ M) :
    Sector χ (M.factor U) := by
  intro g hg y
  obtain ⟨x, rfl⟩ := U.val.mkQ_surjective y
  change U.val.mkQ (M.action.K g x) = χ g • U.val.mkQ x
  calc
    U.val.mkQ (M.action.K g x) = U.val.mkQ (χ g • x) :=
      congrArg U.val.mkQ (hc g hg x)
    _ = χ g • U.val.mkQ x := map_smul U.val.mkQ (χ g) x

end BMSZ.AC.PacketDescent
