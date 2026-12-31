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

/-- Injectivity of the actual radical projection gives positivity on the source. -/
theorem strict_of_radical_injective (hi : M.Invariant B.ker)
    (h : ∀ x, Nonnegative (B x x))
    (hin : Function.Injective (radicalMap B hi).p) :
    ∀ x, x ≠ 0 → 0 < (B x x).re := by
  intro x hx
  apply (mk_ne_iff_positive h x).mp
  intro hx0
  apply hx
  apply hin
  change B.ker.mkQ x = B.ker.mkQ 0
  rw [map_zero]
  exact hx0

end BMSZ.AC.PositiveQuotient
