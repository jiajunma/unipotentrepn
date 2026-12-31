import CombUnipotent.AC.PacketForms
import CombUnipotent.AC.PacketClassExact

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

/-- Separated representatives give an injection of labels into classes. -/
theorem class_injective (hm : ∀ i, Member I χ (f i))
    (hf : ∀ i j, Same (f i) (f j) → i = j) :
    Function.Injective (fun i => toClass I χ (f i) (hm i)) := by
  intro i j h
  exact hf i j (class_exact (hm i) (hm j) h)

end BMSZ.AC.PacketDescent
