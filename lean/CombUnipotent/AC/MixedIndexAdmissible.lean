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
import CombUnipotent.AC.MixedIndexContain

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

/-- Finite compact types imply finite multiplicity of each finite dimensional compact test. -/
theorem mixed_admissible (M : Pair s) (h : FiniteTypes M.action.K) : Admissible M := by
  intro W _ _ _ t
  obtain ⟨S, hSfin, hS⟩ := h t
  haveI : FiniteDimensional ℂ ↥S := hSfin
  have hle := mixed_contain M W t S hS
  haveI : FiniteDimensional ℂ (LinearMap.range (LinearMap.llcomp (σ₁₂ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ) (σ₁₃ := RingHom.id ℂ) ℂ W ↥S M.E S.subtype)) :=
    Module.Finite.range _
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end BMSZ.AC.PacketDescent
