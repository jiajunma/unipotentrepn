import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexFiniteExhaustion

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

/-- Identify a finite indexing family with the quotient by full pair isomorphism. -/
theorem mixed_finite_equiv [Finite L] (F : L → Pair s) (hm : ∀ i, Member I χ (F i)) (hf : ∀ i j, Same (F i) (F j) → i = j) (h : ListBound I χ s (Nat.card L)) :
    ∃ e : L ≃ PacketClass I χ s, ∀ i, e i = toClass I χ (F i) (hm i) := by
  classical
  refine ⟨Equiv.ofBijective (fun i => toClass I χ (F i) (hm i)) ?_, ?_⟩
  · constructor
    · intro i j hij
      exact hf i j (class_exact (hm i) (hm j) hij)
    · intro u
      obtain ⟨M, hM, hMu⟩ := class_representative u
      rcases mixed_finite_exhaustion F hm hf h M hM with ⟨i, hi, -⟩
      exact ⟨i, (class_sound (hm i) hM hi).trans hMu⟩
  · intro i
    rfl

end BMSZ.AC.PacketDescent
