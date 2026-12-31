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

/-- Infinitesimal skew symmetry pulls back along a pair projection. -/
theorem pull_lie (p : HC.Projection M N)
    (hl : ∀ a : real Q, ∀ x y,
      C (N.D (realInclusion Q a) x) y + C x (N.D (realInclusion Q a) y) = 0) :
    ∀ a : real Q, ∀ x y,
      pullForm p.p C (M.D (realInclusion Q a) x) y +
        pullForm p.p C x (M.D (realInclusion Q a) y) = 0 := by
  intro a x y
  change C (p.p (M.D (realInclusion Q a) x)) (p.p y) +
      C (p.p x) (p.p (M.D (realInclusion Q a) y)) = 0
  rw [p.respects.lie (realInclusion Q a) x,
    p.respects.lie (realInclusion Q a) y]
  exact hl a (p.p x) (p.p y)

end BMSZ.AC.PositiveQuotient
