import CombUnipotent.AC.PacketForms
import CombUnipotent.AC.PacketClassInjection
import CombUnipotent.AC.PacketClassSurjection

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

/-- The parameter set identifies the fixed packet with the full pair quotient. -/
theorem good_packet_equiv
    (hm : ∀ i, Member I χ (f i))
    (hf : ∀ i j, Same (f i) (f j) → i = j)
    (h : ListBound I χ s (Nat.card (Labels xs k z))) :
    ∃ e : Labels xs k z ≃ PacketClass I χ s, ∀ i, e i = toClass I χ (f i) (hm i) := by
  refine ⟨Equiv.ofBijective (fun i => toClass I χ (f i) (hm i))
    ⟨class_injective f hm hf, class_surjective f hm hf h⟩, ?_⟩
  intro i
  rfl

end BMSZ.AC.PacketDescent
