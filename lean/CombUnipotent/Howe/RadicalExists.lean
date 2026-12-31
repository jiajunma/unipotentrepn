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

/-- Every nontrivial radical quotient detects a positive vector in the source. -/
theorem positive_of_nontrivial (h : ∀ x, Nonnegative (B x x)) [Nontrivial (X ⧸ B.ker)] :
    ∃ x, 0 < (B x x).re := by
  obtain ⟨z, hz⟩ := exists_ne (0 : X ⧸ B.ker)
  obtain ⟨x, rfl⟩ := B.ker.mkQ_surjective z
  exact ⟨x, (mk_ne_iff_positive h x).mp hz⟩

end BMSZ.AC.PositiveQuotient
