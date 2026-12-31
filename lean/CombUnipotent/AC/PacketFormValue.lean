import CombUnipotent.AC.PacketForms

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

variable {M N : Pair s}
variable {𝔤₀ : Set Q.g} (e : M.E ≃ₗ[ℂ] N.E) (B : Analysis.Positive.Form M.E)

/-- Transport evaluates the old form on both inverse images. -/
theorem transport_apply (x y : N.E) :
    transport M N e B x y = B (e.symm x) (e.symm y) := by rfl

end BMSZ.AC.PacketDescent
