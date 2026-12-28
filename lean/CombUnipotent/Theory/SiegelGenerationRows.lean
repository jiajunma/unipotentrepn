import CombUnipotent.Theory.SiegelGenerationDefect

/-! # Unconditional transition graphs and length bounds in types C, M and D* -/

noncomputable section

namespace BMSZ.Theory.SiegelGeneration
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




theorem highest {b : Bool} (r : SiegelWitt.Row P b) :
    SiegelBasis.HighestWeights b (P.xs.sum/2) :=
  SiegelOrthogonal.highest P r (standard b _)

variable (hs : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar)
include hs

theorem row : ∃ b : Bool, SiegelWitt.Row P b := by
  rcases hs with h|h|h
  · exact ⟨false,show P.s = .C ∨ P.s = .M from .inl h⟩
  · exact ⟨false,show P.s = .C ∨ P.s = .M from .inr h⟩
  exact ⟨true,h⟩

theorem transitions : SiegelSteps.Transitions P := by
  obtain ⟨_,r⟩ := row P hs
  exact SiegelBasis.transitions P r (highest P r)

theorem bounds : SiegelLength.Bounds P := by
  obtain ⟨_,r⟩ := row P hs
  exact SiegelBasis.bounds P r (highest P r)

theorem rallis (c : CW.ClosedRange) : P.Rallis := by
  obtain ⟨_,r⟩ := row P hs
  exact SiegelBasis.rallis P r (highest P r) c

theorem exact_length (c : CW.ClosedRange) (j : Characters P.s) (t : ℕ) :
    AtMost (P.factors.series j).τ t ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ t := by
  obtain ⟨_,r⟩ := row P hs
  exact SiegelBasis.exact_length P r (highest P r) c j t

end BMSZ.Theory.SiegelGeneration
