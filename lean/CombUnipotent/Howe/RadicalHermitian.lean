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

/-- The descended form has Hermitian symmetry on the actual quotient. -/
theorem descended_hermitian (h : ∀ x, Nonnegative (B x x)) :
    ∀ x y, conj (descended h y x) = descended h x y := by
  intro x y
  obtain ⟨x, rfl⟩ := B.ker.mkQ_surjective x
  obtain ⟨y, rfl⟩ := B.ker.mkQ_surjective y
  simp only [Analysis.Positive.descended_mk]
  exact Analysis.Positive.hermitian h x y

end BMSZ.AC.PositiveQuotient
