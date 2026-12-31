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
import CombUnipotent.AC.MixedIndexStage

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

/-- Any Lie invariant subspace containing the initial compact space contains its pair hull. -/
theorem mixed_hull (M : Pair s) (B U : Submodule ℂ M.E) (hb : M.action.Stable B) (h : B ≤ U) (hu : ∀ a x, x ∈ U → M.action.D a x ∈ U) : (M.action.hull B hb).val ≤ U := by
  change (⨆ n, M.action.stage B n) ≤ U
  exact iSup_le fun n => mixed_stage M B U h hu n

end BMSZ.AC.PacketDescent
