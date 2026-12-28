import CombUnipotent.Theory.SiegelBoundaryQuaternion

/-! # Evaluation on every smaller source of the residual quotient -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

theorem lower (hc : P.s = .Cstar) (Z : P.family.Residue (Lower P.xs)) :
    SiegelResidual.Evaluations P.factors Z := by
  intro j
  apply SiegelDistribution.distribution _ _ (SiegelVacuum.lower Z P.setup P.factors.k hc j)
    (Z.phase j)
  intro t
  rw [star_phase _ _ (Z.phase j) hc t,SiegelResidual.dual_power P.factors Z j hc P.setup
    P.supported]
  change (1:ℂ) * 1 * _ = _
  rw [one_mul,one_mul]

end BMSZ.Theory.SiegelBoundary
