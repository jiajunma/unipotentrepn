import CombUnipotent.AC.PacketForms
import CombUnipotent.AC.PacketRealPositive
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
open scoped ComplexConjugate
open Orbit Counting Quaternionic

variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}
  (f : Labels xs k z → Pair s)

/-- Real compact invariance and positivity on the constructed labels pass to every packet member. -/
theorem good_packet_positive
    (hm : ∀ i, Member I χ (f i))
    (hf : ∀ i j, Same (f i) (f j) → i = j)
    (h : ListBound I χ s (Nat.card (Labels xs k z)))
    (𝔤₀ : Set Q.g)
    (hp : ∀ i, ∃ B : Analysis.Positive.Form (f i).E, PositiveOn 𝔤₀ (f i) B)
    (M : Pair s) (hM : Member I χ M) :
    ∃ B : Analysis.Positive.Form M.E, PositiveOn 𝔤₀ M B := by
  obtain ⟨i, hi, -⟩ := good_packet_exhaustion f hm hf h M hM
  obtain ⟨B, hB⟩ := hp i
  exact positive_of_same hi B hB

end BMSZ.AC.PacketDescent
