import CombUnipotent.Howe.PositiveRadicalMap

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- Strict positivity of the pullback along an injective map. -/
theorem pull_strict (f : X →ₗ[ℂ] Y) (hf : Function.Injective f)
    (hp : ∀ y, y ≠ 0 → 0 < (C y y).re) :
    ∀ x, x ≠ 0 → 0 < (pullForm f C x x).re := by
  intro x hx
  change 0 < (C (f x) (f x)).re
  apply hp (f x)
  intro hfx
  apply hx
  apply hf
  simpa using hfx

end BMSZ.AC.PositiveQuotient
