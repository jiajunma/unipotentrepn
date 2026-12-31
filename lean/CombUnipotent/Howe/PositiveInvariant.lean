import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.LieRealExtension
import CombUnipotent.Howe.PositiveStable
import CombUnipotent.Howe.PositiveLie

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Analysis.Polar.Lie Analysis.RootDensity

/-- The orthogonal to a subpair is a subpair for both full actions. -/
theorem invariant_orthogonal [FiniteDimensional ℂ V] (hs : Sheet s)
    (hU : M.Invariant U)
    (hk : ∀ k : s.realCompact, ∀ x y, B (M.K k.val x) (M.K k.val y) = B x y)
    (hl : ∀ a : real Q, ∀ x y,
      B (M.D (realInclusion Q a) x) y + B x (M.D (realInclusion Q a) y) = 0) :
    M.Invariant (U.orthogonalBilin B) := by
  constructor
  · exact stable_orthogonal hs hU.1 hk
  · intro a x hx
    exact lie_orthogonal hU hl a x hx

end BMSZ.AC.PositiveQuotient
