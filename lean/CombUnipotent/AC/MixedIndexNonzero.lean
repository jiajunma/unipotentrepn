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

/-- Nonzero fibres of the rank reading force nonzero inducing pairs. -/
theorem mixed_nonzero (F : L → Pair s) (R : Pair s → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hz : ∀ i, Subsingleton (F i).E → ∀ x, R (F i) x = 0)
    (hr : ∀ i x, R (F i) x = if π x = i then 1 else 0) :
    ∀ i, Nontrivial (F i).E := by
  intro i
  obtain ⟨x, hx⟩ := ho i
  rcases subsingleton_or_nontrivial (F i).E with hE | hE
  · have h := hz i hE x
    rw [hr i x, if_pos hx] at h
    simp at h
  · exact hE

end BMSZ.AC.PacketDescent
