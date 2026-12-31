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

/-- Pullback of the descended form along the quotient map recovers the original form. -/
theorem pull_descended (h : ∀ x, Nonnegative (B x x)) :
    pullForm B.ker.mkQ (descended h) = B := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact Analysis.Positive.descended_mk h x y

end BMSZ.AC.PositiveQuotient
