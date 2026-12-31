import CombUnipotent.LeviExtension.PencilRankRank
import CombUnipotent.LeviExtension.PencilRankEvaluation
import CombUnipotent.LeviExtension.PencilInducedCoefficient

/-! # The pencil rank cycle satisfies the coefficient formula at D.unmark -/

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

/-- The pencil rank cycle satisfies the coefficient formula at D.unmark. -/
theorem pencil_rank_coefficient (hr : RowType Q ξ.dual 0)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) :
    inductionMap ξ.dual (kappa ξ xs.sum j) (pencilRankCycle (orbitRanks Q (cols Y)) N) (point D.unmark) =
      (pencilRankCycle (orbitRanks Q (cols Y)) N) (point Y) *
        SYD.multiplicity ξ.dual (kappa ξ xs.sum j) (rows Y) := by
  have hm := pencil_rank_rank N (xs := cols Y) hr
  have hcoef := SYD.Over.coefficient hm hy ha
  rw [he]
  exact hcoef

end BMSZ.Theory.LeviExtension.Effective
