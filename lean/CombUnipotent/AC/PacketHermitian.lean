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

/-- Hermitian symmetry survives the change of pair. -/
theorem transport_hermitian (hb : ∀ x y, conj (B y x) = B x y) :
    ∀ x y, conj (transport M N e B y x) = transport M N e B x y := by
  intro x y
  simpa [transport] using hb (e.symm x) (e.symm y)

end BMSZ.AC.PacketDescent
