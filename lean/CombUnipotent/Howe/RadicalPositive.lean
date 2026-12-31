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

/-- The nonzero quotient classes are exactly the strictly positive vectors. -/
theorem mk_ne_iff_positive (h : ∀ x, Nonnegative (B x x)) (x : X) :
    B.ker.mkQ x ≠ 0 ↔ 0 < (B x x).re := by
  have he : B.ker.mkQ x = 0 ↔ x ∈ B.ker :=
    Submodule.Quotient.mk_eq_zero B.ker
  constructor
  · intro hx
    have hre : (B x x).re ≠ 0 := by
      intro hre
      exact hx (he.mpr ((Analysis.Positive.null_iff h x).mp hre))
    exact lt_of_le_of_ne (h x).1 (Ne.symm hre)
  · intro hpos hx
    have hre : (B x x).re = 0 :=
      (Analysis.Positive.null_iff h x).mpr (he.mp hx)
    exact (ne_of_gt hpos) hre

end BMSZ.AC.PositiveQuotient
