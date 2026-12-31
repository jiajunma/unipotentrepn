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

/-- Pullback along a pair projection retains every compact component and the covering kernel. -/
theorem pull_compact (p : HC.Projection M N)
    (hk : ∀ k : s.realCompact, ∀ x y, C (N.K k.val x) (N.K k.val y) = C x y) :
    ∀ k : s.realCompact, ∀ x y,
      pullForm p.p C (M.K k.val x) (M.K k.val y) = pullForm p.p C x y := by
  intro k x y
  change C (p.p (M.K k.val x)) (p.p (M.K k.val y)) =
    C (p.p x) (p.p y)
  rw [p.respects.compact k.val x, p.respects.compact k.val y]
  exact hk k (p.p x) (p.p y)

end BMSZ.AC.PositiveQuotient
