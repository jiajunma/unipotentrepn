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

/-- The descended form has the real infinitesimal skew symmetry. -/
theorem descended_lie (hi : M.Invariant B.ker) (h : ∀ x, Nonnegative (B x x))
    (hl : ∀ a : real Q, ∀ x y,
      B (M.D (realInclusion Q a) x) y + B x (M.D (realInclusion Q a) y) = 0) :
    ∀ a : real Q, ∀ x y,
      descended h ((HC.quotient hi).D (realInclusion Q a) x) y +
        descended h x ((HC.quotient hi).D (realInclusion Q a) y) = 0 := by
  intro a z w
  obtain ⟨x, rfl⟩ := B.ker.mkQ_surjective z
  obtain ⟨y, rfl⟩ := B.ker.mkQ_surjective w
  rw [← (HC.projection hi).lie (realInclusion Q a) x,
    ← (HC.projection hi).lie (realInclusion Q a) y,
    descended_mk, descended_mk]
  exact hl a x y

end BMSZ.AC.PositiveQuotient
