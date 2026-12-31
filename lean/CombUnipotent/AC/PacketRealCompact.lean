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

/-- Transport preserves the form on the full preimage of the compact real form. -/
theorem transport_real_compact (he : HC.Respects M.action N.action e.toLinearMap) (hb : ∀ g : s.realCompact, ∀ x y, B (M.action.K g.val x) (M.action.K g.val y) = B x y) : ∀ g : s.realCompact, ∀ x y, transport M N e B (N.action.K g.val x) (N.action.K g.val y) = transport M N e B x y := by
  intro g x y
  have hinv (z : N.E) :
      e.symm (N.action.K g.val z) = M.action.K g.val (e.symm z) := by
    apply e.injective
    simpa using (he.compact g.val (e.symm z)).symm
  change B (e.symm (N.action.K g.val x)) (e.symm (N.action.K g.val y)) =
    B (e.symm x) (e.symm y)
  rw [hinv x, hinv y]
  exact hb g (e.symm x) (e.symm y)

end BMSZ.AC.PacketDescent
