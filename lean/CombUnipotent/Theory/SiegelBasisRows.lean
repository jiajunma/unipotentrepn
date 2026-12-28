import CombUnipotent.Theory.SiegelBasisSigns

/-! # Only the standard compact highest-weight list is needed -/

noncomputable section

namespace BMSZ.Theory.SiegelBasis
open BMSZ.Theory Analysis
open scoped Classical ComplexConjugate Matrix
open Module SiegelGenerator

open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)


/-- This input is independent of the Siegel problem, its real form,
choice of lifts, and section coordinates. -/
def HighestWeights (b : Bool) (n : ℕ) : Prop :=
  SiegelColumns.Classification (standard b n) n

variable {b : Bool} (r : SiegelWitt.Row P b) (h : HighestWeights b (P.xs.sum/2))
include r h

theorem columns : SiegelColumns.Data P := by
  have he := exists_basis P r
  have hp : SiegelHighest.Paired (standard b (P.xs.sum/2)) := paired rfl
  cases b
  · exact Or.inl ⟨r,_,_,he,hp,h⟩
  exact Or.inr ⟨r,_,_,he,hp,h⟩

theorem transitions : SiegelSteps.Transitions P :=
  SiegelColumns.transitions P (columns P r h)

theorem bounds : SiegelLength.Bounds P :=
  SiegelColumns.bounds P (columns P r h)

theorem rallis (c : CW.ClosedRange) : P.Rallis :=
  SiegelColumns.rallis P (columns P r h) c

theorem exact_length (c : CW.ClosedRange) (j : Characters P.s) (t : ℕ) :
    AtMost (P.factors.series j).τ t ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ t :=
  SiegelColumns.exact_length P (columns P r h) c j t

end BMSZ.Theory.SiegelBasis
