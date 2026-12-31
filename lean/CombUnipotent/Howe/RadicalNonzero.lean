import CombUnipotent.Howe.PositiveRadicalMap
import CombUnipotent.Howe.RadicalPositive

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- One strictly positive vector gives a nonzero radical quotient. -/
theorem nontrivial_quotient (h : ∀ x, Nonnegative (B x x))
    (hx : ∃ x, 0 < (B x x).re) :
    Nontrivial (X ⧸ B.ker) := by
  obtain ⟨x, hx⟩ := hx
  exact ⟨⟨B.ker.mkQ x, 0, (mk_ne_iff_positive h x).mpr hx⟩⟩

end BMSZ.AC.PositiveQuotient
