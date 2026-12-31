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

/-- Transport preserves infinitesimal invariance in each specified real direction. -/
theorem transport_lie (he : HC.Respects M.action N.action e.toLinearMap)
    (hb : ∀ a ∈ 𝔤₀, ∀ x y, B (M.action.D a x) y + B x (M.action.D a y) = 0) :
    ∀ a ∈ 𝔤₀, ∀ x y,
      transport M N e B (N.action.D a x) y +
        transport M N e B x (N.action.D a y) = 0 := by
  intro a ha x y
  have hinv (z : N.E) : e.symm (N.action.D a z) = M.action.D a (e.symm z) := by
    apply e.injective
    simpa using (he.lie a (e.symm z)).symm
  change B (e.symm (N.action.D a x)) (e.symm y) +
    B (e.symm x) (e.symm (N.action.D a y)) = 0
  rw [hinv x, hinv y]
  exact hb a ha _ _

end BMSZ.AC.PacketDescent
