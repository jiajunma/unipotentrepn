import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Howe.RadicalPullHermitian
import CombUnipotent.Howe.RadicalPullStrict
import CombUnipotent.Howe.RadicalPullCompact
import CombUnipotent.Howe.RadicalPullLie

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- The positive quotient form yields a strictly positive full-pair form on the original pair under injectivity. -/
theorem form_of_injective
    (p : HC.Projection M N) (hin : Function.Injective p.p) (C : Analysis.Positive.Form Y)
    (he : ∀ x y, conj (C y x) = C x y) (hp : ∀ y, y ≠ 0 → 0 < (C y y).re)
    (hk : ∀ k : s.realCompact, ∀ x y, C (N.K k.val x) (N.K k.val y) = C x y)
    (hl : ∀ a : real Q, ∀ x y, C (N.D (realInclusion Q a) x) y + C x (N.D (realInclusion Q a) y) = 0) :
    ∃ A : Analysis.Positive.Form X, (∀ x y, A x y = C (p.p x) (p.p y)) ∧
      (∀ x y, conj (A y x) = A x y) ∧ (∀ x, x ≠ 0 → 0 < (A x x).re) ∧
      (∀ k : s.realCompact, ∀ x y, A (M.K k.val x) (M.K k.val y) = A x y) ∧
      (∀ a : real Q, ∀ x y, A (M.D (realInclusion Q a) x) y + A x (M.D (realInclusion Q a) y) = 0) := by
  refine ⟨pullForm p.p C, fun x y => rfl, pull_hermitian p.p he, pull_strict p.p hin hp, pull_compact p hk, pull_lie p hl⟩

end BMSZ.AC.PositiveQuotient
