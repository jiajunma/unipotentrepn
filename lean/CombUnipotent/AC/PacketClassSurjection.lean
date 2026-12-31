import CombUnipotent.AC.PacketForms
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketExhaustion
import CombUnipotent.AC.PacketClassSound

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open scoped ComplexConjugate
open Orbit Counting Quaternionic

variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}
  (f : Labels xs k z → Pair s)

/-- The finite list bound makes the map to actual classes onto. -/
theorem class_surjective
    (hm : ∀ i, Member I χ (f i))
    (hf : ∀ i j, Same (f i) (f j) → i = j)
    (h : ListBound I χ s (Nat.card (Labels xs k z))) :
    Function.Surjective (fun i => toClass I χ (f i) (hm i)) := by
  intro u
  obtain ⟨M, hM, hMu⟩ := class_representative (I := I) (χ := χ) u
  obtain ⟨i, hi, _⟩ := good_packet_exhaustion f hm hf h M hM
  exact ⟨i, (class_sound (I := I) (χ := χ) (hm i) hM hi).trans hMu⟩

end BMSZ.AC.PacketDescent
