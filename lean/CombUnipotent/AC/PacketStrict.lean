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

/-- Transport preserves strict positivity on nonzero vectors. -/
theorem transport_strict (hb : ∀ x, x ≠ 0 → 0 < (B x x).re) : ∀ x, x ≠ 0 → 0 < (transport M N e B x x).re := by
  intro x hx
  have hx' : e.symm x ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg e h
  simpa [transport] using hb (e.symm x) hx'

end BMSZ.AC.PacketDescent
