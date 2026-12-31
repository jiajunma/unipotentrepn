import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.LieRealExtension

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

/-- The skew identity preserves the right orthogonal in real directions. -/
theorem real_lie (hU : M.Invariant U) (hl : ∀ a : real Q, ∀ x y, B (M.D (realInclusion Q a) x) y + B x (M.D (realInclusion Q a) y) = 0) (a : real Q) {x : X} (hx : x ∈ U.orthogonalBilin B) : M.D (realInclusion Q a) x ∈ U.orthogonalBilin B := by
  rw [Submodule.mem_orthogonalBilin] at hx ⊢
  intro u hu
  have hDu : M.D (realInclusion Q a) u ∈ U := hU.2 _ _ hu
  have hzero : B (M.D (realInclusion Q a) u) x = 0 := hx _ hDu
  have hskew := hl a u x
  rw [hzero, zero_add] at hskew
  exact hskew

end BMSZ.AC.PositiveQuotient
