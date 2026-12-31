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

/-- A surjection onto a nonzero positive space supplies a positive vector upstairs. -/
theorem pull_witness [Nontrivial Y] (f : X →ₗ[ℂ] Y) (hf : Function.Surjective f)
    (hp : ∀ y, y ≠ 0 → 0 < (C y y).re) :
    ∃ x, 0 < (pullForm f C x x).re := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨x, hx⟩ := hf y
  refine ⟨x, ?_⟩
  change 0 < (C (f x) (f x)).re
  rw [hx]
  exact hp y hy

end BMSZ.AC.PositiveQuotient
