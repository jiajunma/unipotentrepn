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

/-- A quotient by a zero kernel is a full pair isomorphism. -/
theorem mixed_zero_kernel (M : Pair s) (U : M.action.Parts) (hz : Subsingleton (M.part U).E) :
    Same M (M.factor U) := by
  have hU : U.val = ⊥ := by
    apply le_antisymm
    · intro x hx
      have h : (⟨x, hx⟩ : (M.part U).E) = 0 := hz.elim _ _
      have hx0 : x = 0 := by
        simpa using congrArg Subtype.val h
      simpa [hx0]
    · exact bot_le
  have hinj : Function.Injective U.val.mkQ := by
    apply LinearMap.ker_eq_bot.mp
    rw [U.val.ker_mkQ, hU]
  refine ⟨LinearEquiv.ofBijective U.val.mkQ ⟨hinj, U.val.mkQ_surjective⟩, ?_⟩
  exact HC.projection U.prop

end BMSZ.AC.PacketDescent
