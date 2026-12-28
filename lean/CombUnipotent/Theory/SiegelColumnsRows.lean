import CombUnipotent.Theory.SiegelColumnsShape

/-! # Classification on one compact factor supplies the full row -/

noncomputable section

namespace BMSZ.Theory.SiegelColumns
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
open SiegelRegular
open SiegelProper

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)


def Data : Prop :=
  (∃ (_ : P.s = .C ∨ P.s = .M) (m : ℕ) (Q : Form (Fin m) false),
    Nonempty (SiegelWitt.Basis P.factors.chart Q) ∧ Paired Q ∧ Classification Q (P.xs.sum/2)) ∨
  (∃ (_ : P.s = .Dstar) (m : ℕ) (Q : Form (Fin m) true),
    Nonempty (SiegelWitt.Basis P.factors.chart Q) ∧ Paired Q ∧ Classification Q (P.xs.sum/2))

theorem principal (h : Data P) : SiegelPrincipalWord.Data P := by
  rcases h with ⟨hs,m,Q,⟨E⟩,p,l⟩|⟨hs,m,Q,⟨E⟩,p,l⟩
  · refine Or.inl ⟨hs,m,Q,E,p,?_⟩
    let a := SiegelCompact.operators P E (hs.imp_right Or.inl)
    exact spectrum (SiegelProper.ordinary P E hs) a (SiegelWitt.rank P E hs) _ _ l
  refine Or.inr ⟨hs,m,Q,E,p,?_⟩
  let a := SiegelCompact.operators P E (.inr (.inr hs))
  exact spectrum (SiegelProper.quaternion P E hs) a (SiegelWitt.rank P E hs) _ _ l

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelPrincipalWord.transitions P (principal P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelPrincipalWord.bounds P (principal P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelPrincipalWord.rallis P (principal P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelPrincipalWord.exact_length P (principal P h) c j r

end BMSZ.Theory.SiegelColumns
