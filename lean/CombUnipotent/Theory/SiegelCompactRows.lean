import CombUnipotent.Theory.SiegelCompactActions

/-! # Spectral criterion for the three group rows -/

noncomputable section

namespace BMSZ.Theory.SiegelCompact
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

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)

def operators {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
    (E : SiegelWitt.Basis P.factors.chart Q) (hs : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar) :
    E.Actions (sections P) :=
  actions E (sections P) (P.family.phase P.factors.k).large
    (P.factors.natural (SiegelFactors.first P.s)).continuous (SiegelGraph.normalized P hs)

def Data : Prop :=
  (∃ (hs : P.s = .C ∨ P.s = .M) (m : ℕ) (Q : Form (Fin m) false)
    (E : SiegelWitt.Basis P.factors.chart Q),
    SiegelRotation.ordinary P E (operators P E (hs.imp_right Or.inl)) hs) ∨
  (∃ (hs : P.s = .Dstar) (m : ℕ) (Q : Form (Fin m) true)
    (E : SiegelWitt.Basis P.factors.chart Q),
    SiegelRotation.quaternion P E (operators P E (.inr (.inr hs))) hs)

theorem witt (h : Data P) : SiegelWitt.Data P := by
  rcases h with ⟨hs,m,Q,E,H⟩|⟨hs,m,Q,E,H⟩
  · exact ordinary_rows P E _ hs H
  exact quaternion_rows P E _ hs H

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelWitt.transitions P (witt P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelWitt.bounds P (witt P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelWitt.rallis P (witt P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelWitt.exact_length P (witt P h) c j r

end BMSZ.Theory.SiegelCompact
