import CombUnipotent.LeviExtension.PencilRankRank
import CombUnipotent.LeviExtension.PencilInducedCoefficient
import CombUnipotent.LeviExtension.PencilRankEvaluation

/-! # Apply the rank envelope to the zero-coefficient criterion -/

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
    {T : End ℂ V} {D : ILS} {Y : SYD} {ξ : Kind} {j : ℕ} {c : Signs}
open BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag

/-- Apply the rank envelope to the zero-coefficient criterion. -/
theorem pencil_rank_negative (hr : RowType Q ξ.dual 0) (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hbad : ¬ (exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1)) :
    inductionMap ξ.dual (kappa ξ xs.sum j) (pencilRankCycle (orbitRanks Q (cols Y)) N) (point D.unmark) = (0 : ℤ) := by
  exact pencil_induced_coefficient hy (pencil_rank_rank N (xs := cols Y) (κ := ξ.dual) hr) hbad

end BMSZ.Theory.LeviExtension.Effective
