import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.LieRealExtension
import CombUnipotent.Howe.PositiveRealLie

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

/-- Complex linearity gives Lie stability from the two real summands. -/
theorem lie_orthogonal (hU : M.Invariant U)
    (hl : ∀ a : real Q, ∀ x y, B (M.D (realInclusion Q a) x) y + B x (M.D (realInclusion Q a) y) = 0)
    (a : Q.g) (x : X) (hx : x ∈ U.orthogonalBilin B) :
    M.D a x ∈ U.orthogonalBilin B := by
  obtain ⟨b, c, hbc⟩ := BMSZ.AC.real_split a
  have hb := real_lie hU hl b hx
  have hc := real_lie hU hl c hx
  rw [hbc, map_add, map_smul]
  simpa only [LinearMap.add_apply, LinearMap.smul_apply] using
    (U.orthogonalBilin B).add_mem hb
      ((U.orthogonalBilin B).smul_mem Complex.I hc)

end BMSZ.AC.PositiveQuotient
