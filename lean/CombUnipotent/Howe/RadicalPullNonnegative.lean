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

/-- The diagonal of the pulled form is real and nonnegative. -/
theorem pull_nonnegative (f : X →ₗ[ℂ] Y)
    (he : ∀ x y, conj (C y x) = C x y)
    (hp : ∀ y, y ≠ 0 → 0 < (C y y).re) :
    ∀ x, Nonnegative (pullForm f C x x) := by
  intro x
  change 0 ≤ (C (f x) (f x)).re ∧ (C (f x) (f x)).im = 0
  constructor
  · by_cases h : f x = 0
    · rw [h]
      simp
    · exact le_of_lt (hp (f x) h)
  · have h := congrArg Complex.im (he (f x) (f x))
    rw [Complex.conj_im] at h
    linarith

end BMSZ.AC.PositiveQuotient
