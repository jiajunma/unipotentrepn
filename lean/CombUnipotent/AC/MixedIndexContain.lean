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

/-- An intertwining space with values in a fixed subspace lies in the range of postcomposition. -/
theorem mixed_contain (M : Pair s) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (t : G →* End ℂ W) (S : Submodule ℂ M.E) (h : ∀ f : W →ₗ[ℂ] M.E, (∀ k w, f (t k w) = M.action.K k (f w)) → ∀ w, f w ∈ S) : Submodule.span ℂ {f : W →ₗ[ℂ] M.E | ∀ k w, f (t k w) = M.action.K k (f w)} ≤ LinearMap.range (LinearMap.llcomp (σ₁₂ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ) (σ₁₃ := RingHom.id ℂ) ℂ W ↥S M.E S.subtype) := by
  apply Submodule.span_le.mpr
  intro f hf
  exact ⟨f.codRestrict S (h f hf), by ext w; rfl⟩

end BMSZ.AC.PacketDescent
