import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.Source
import CombUnipotent.Howe.RestrictedBidual
import CombUnipotent.Howe.AlgebraicSchur
import CombUnipotent.AC.MixedIndexGrow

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
open BMSZ.Analysis.SectionTen.HarishChandra

/-- A Lie invariant subspace containing the generators contains all derivative stages. -/
theorem mixed_stage (M : Pair s) (B U : Submodule ℂ M.E) (h : B ≤ U)
    (hu : ∀ a x, x ∈ U → M.action.D a x ∈ U) (n : ℕ) :
    M.action.stage B n ≤ U := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
      cases n with
      | zero => exact h
      | succ n =>
          exact mixed_grow M (M.action.stage B (n + 1)) U ih hu

end BMSZ.AC.PacketDescent
