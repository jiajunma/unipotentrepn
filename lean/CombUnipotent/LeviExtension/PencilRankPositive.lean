import CombUnipotent.LeviExtension.PencilRankCoefficient
import CombUnipotent.LeviExtension.PencilRankEvaluation
import CombUnipotent.LeviExtension.PencilRankRank
import CombUnipotent.LeviExtension.PencilInducedCoefficient

/-! # The coefficient formula evaluates the pencil rank cycle positively -/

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

/-- The coefficient formula evaluates the pencil rank cycle positively. -/
theorem pencil_rank_positive {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (N : Type) [AddCommGroup N] [Module ℂ N] [Module (Poly V) N]
    [IsScalarTower ℂ (Poly V) N] [FiniteDimensional ℂ V] {Q : ClassicalSpace V}
    {D : ILS} {Y : SYD} {ξ : Kind} {j : ℕ} {c : Signs}
    (hr : RowType Q ξ.dual 0)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c))
    (hv : point Y ∈ (orbitRanks Q (cols Y)).points) :
    inductionMap ξ.dual (kappa ξ xs.sum j) (pencilRankCycle (orbitRanks Q (cols Y)) N) (point D.unmark) =
      ((SYD.multiplicity ξ.dual (kappa ξ xs.sum j) (rows Y) *
        finrank ℂ (Fibre N ((orbitRanks Q (cols Y)).matrix (point Y))) : ℕ) : ℤ) := by
  have hm := pencil_rank_rank N (xs := cols Y) hr
  have hc := SYD.Over.coefficient hm hy ha
  have hev := pencil_rank_evaluation (orbitRanks Q (cols Y)) N hv
  rw [he, hc, hev, Nat.cast_mul]
  exact mul_comm _ _

end BMSZ.Theory.LeviExtension.Effective
