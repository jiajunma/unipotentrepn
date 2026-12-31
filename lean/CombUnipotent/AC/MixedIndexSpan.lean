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
import CombUnipotent.AC.MixedIndexHull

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

/-- A finite generating set for the initial compact space generates its full pair hull under Lie operators. -/
theorem mixed_span (M : Pair s) (B : Submodule ℂ M.E) (hb : M.action.Stable B)
    (hf : FiniteDimensional ℂ B) (ht : (M.action.hull B hb).val = ⊤) :
    Generated M := by
  classical
  obtain ⟨t, hs⟩ := Module.Finite.iff_fg.mp hf
  refine ⟨t, ?_⟩
  intro U hU hD
  have hBU : B ≤ U := by
    rw [← hs]
    exact Submodule.span_le.mpr (by
      intro x hx
      exact hU x (by simpa using hx))
  refine le_antisymm le_top ?_
  rw [← ht]
  exact mixed_hull M B U hb hBU hD

end BMSZ.AC.PacketDescent
