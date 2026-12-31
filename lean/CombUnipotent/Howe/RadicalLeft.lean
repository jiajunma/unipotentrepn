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

/-- A semidefinite form is strictly positive precisely when the radical is zero. -/
theorem ker_bot_iff_strict (h : ∀ x, Nonnegative (B x x)) :
    B.ker = ⊥ ↔ ∀ x, x ≠ 0 → 0 < (B x x).re := by
  constructor
  · intro hker x hx
    have hne : (B x x).re ≠ 0 := by
      intro hz
      apply hx
      have hxker : x ∈ B.ker := (Analysis.Positive.null_iff h x).1 hz
      rw [hker] at hxker
      simpa using hxker
    exact lt_of_le_of_ne (h x).1 (Ne.symm hne)
  · intro hpos
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_bot]
      by_contra hx0
      have hp := hpos x hx0
      have hz : (B x x).re = 0 := (Analysis.Positive.null_iff h x).2 hx
      exact (ne_of_gt hp) hz
    · exact bot_le

end BMSZ.AC.PositiveQuotient
