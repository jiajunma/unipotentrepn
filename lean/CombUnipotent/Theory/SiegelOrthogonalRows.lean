import CombUnipotent.Theory.SiegelOrthogonalList

/-! # Reduction of the three compact length calculations to generation -/

noncomputable section

namespace BMSZ.Theory.SiegelOrthogonal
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


open SiegelPropagation

variable {b : Bool} (r : SiegelWitt.Row P b)

include r in
theorem compact : CompactSpace (SiegelProper.H (SiegelBasis.standard b (P.xs.sum/2))) := by
  obtain ⟨E⟩ := SiegelBasis.exists_basis P r
  cases b
  · exact (SiegelProper.ordinary P E r).sheet.space E
  exact (SiegelProper.quaternion P E r).sheet.space E

variable (g : Generated (SiegelBasis.standard b (P.xs.sum/2)))
include r g

theorem highest : SiegelBasis.HighestWeights b (P.xs.sum/2) := by
  obtain ⟨E⟩ := SiegelBasis.exists_basis P r
  let _ := compact P r
  exact standard b _ (SiegelPrincipalWord.dimension P E) g

theorem transitions : SiegelSteps.Transitions P :=
  SiegelBasis.transitions P r (highest P r g)

theorem bounds : SiegelLength.Bounds P :=
  SiegelBasis.bounds P r (highest P r g)

theorem rallis (c : CW.ClosedRange) : P.Rallis :=
  SiegelBasis.rallis P r (highest P r g) c

theorem exact_length (c : CW.ClosedRange) (j : Characters P.s) (t : ℕ) :
    AtMost (P.factors.series j).τ t ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ t :=
  SiegelBasis.exact_length P r (highest P r g) c j t

end BMSZ.Theory.SiegelOrthogonal
