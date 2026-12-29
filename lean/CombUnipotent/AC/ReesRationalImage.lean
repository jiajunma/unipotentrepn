import CombUnipotent.AC.Module
import CombUnipotent.Analysis.IntegralPolarPolynomial

/-! # Images of rational actions of the full compact cover
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q}
    {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {v : G → Module.End ℂ M} {w : G → Module.End ℂ N}

theorem rational_image (hv : Rational s v) (q : M →ₗ[ℂ] N) (hq : Function.Surjective q) (e : ∀ g x, q (v g x) = w g (q x)) :
  Rational s w := by
  intro y
  obtain ⟨x, rfl⟩ := hq y
  obtain ⟨A, B, hA, hB, h⟩ := hv x
  refine ⟨_, _, hA.post q, hB.post q, ?_⟩
  intro g
  simpa [map_smul, e, map_add] using congrArg q (h g)

end BMSZ.AC.Rees
