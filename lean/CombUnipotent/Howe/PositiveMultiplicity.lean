import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.RestrictedBidual

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {N : HC s Y} {p : X →ₗ[ℂ] Y}

/-- The classical finite length theorem supplies the compact multiplicities on the quotient. -/
theorem finite_quotient [FiniteDimensional ℂ V] (hs : ClassicalCover s) (ht : M.FiniteLength)
    (hp : Function.Surjective p) (hr : HC.Respects M N p) : FiniteTypes N.K := by
  exact N.finiteTypes_of_length hs (hr.of_surjective hp ht)

end BMSZ.AC.PositiveQuotient
