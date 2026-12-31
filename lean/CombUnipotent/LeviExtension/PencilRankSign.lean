import CombUnipotent.LeviExtension.PencilRankModel
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Orbit.SignedRecognition

/-! # The point condition transfers the fitted value pair to the positive grading -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment.Cycle
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {κ : Kind} {v : SYD.Point}
    {T : End ℂ V} {D : ILS} {Y : SYD}

/-- The point condition transfers the fitted value pair to the positive grading. -/
theorem pencil_rank_sign {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {Y : SYD} (hf : Fits Q T D) (he : point D.unmark = point Y) : Fits Q T (MYD.positive Y) := by
  apply Graded.fits_iff.mpr
  intro n
  rw [MYD.positive_unmark Y, ← point_eq.mp he n]
  exact Graded.fits_iff.mp hf n

end BMSZ.Theory.LeviExtension.Effective
