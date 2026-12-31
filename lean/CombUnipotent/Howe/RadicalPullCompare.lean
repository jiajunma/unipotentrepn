import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Howe.RadicalPullKernel
import CombUnipotent.Howe.RadicalPullNonnegative
import CombUnipotent.Howe.RadicalLeft

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- A nonnegative form pulled from a strictly positive space is definite exactly for injective maps. -/
theorem pull_strict_iff (f : X →ₗ[ℂ] Y)
    (he : ∀ x y, conj (C y x) = C x y)
    (hp : ∀ y, y ≠ 0 → 0 < (C y y).re) :
    (∀ x, x ≠ 0 → 0 < (pullForm f C x x).re) ↔ Function.Injective f := by
  rw [← ker_bot_iff_strict (B := pullForm f C) (pull_nonnegative f he hp),
    pull_kernel f hp, LinearMap.ker_eq_bot]

end BMSZ.AC.PositiveQuotient
