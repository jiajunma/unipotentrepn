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

/-- Hermitian symmetry survives pullback along any complex linear map. -/
theorem pull_hermitian (f : X →ₗ[ℂ] Y) (he : ∀ x y, conj (C y x) = C x y) :
    ∀ x y, conj (pullForm f C y x) = pullForm f C x y := by
  intro x y
  exact he (f x) (f y)

end BMSZ.AC.PositiveQuotient
