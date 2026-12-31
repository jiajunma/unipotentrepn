import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketExhaustion

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open Orbit Counting Quaternionic SignatureCounts

variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}

/-- The list inequality forces an omitted member to coincide with a constructed label. -/
theorem missing_refutes_bound
    (f : Labels xs k z → Pair s)
    (hm : ∀ i, Member I χ (f i))
    (hf : ∀ i j, Same (f i) (f j) → i = j)
    (M : Pair s) (hM : Member I χ M)
    (h : ∀ i, ¬ Same (f i) M) :
    ¬ListBound I χ s (Nat.card (Labels xs k z)) := by
  intro hbound
  obtain ⟨i, hi, -⟩ := good_packet_exhaustion f hm hf hbound M hM
  exact h i hi

end BMSZ.AC.PacketDescent
