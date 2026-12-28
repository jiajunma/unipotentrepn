import CombUnipotent.Theory.SiegelWittChart

/-! # Length and comparison from compact data in a single null basis -/

noncomputable section

namespace BMSZ.Theory.SiegelWitt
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

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)

def compactData {m : ℕ} {Q : Form (Fin m) false}
    (E : Basis P.factors.chart Q) (a : E.Actions (sections P))
    (hs : P.s = .C ∨ P.s = .M) : Prop :=
  let G := E.chart a (rank P E hs)
  let B := E.model (G := G) rfl
  ∃ h : Regular G,
    (G.columns (direction P B (hs.imp_right Or.inl) h (directions P B (E.balanced rfl)))
      (orthogonal P G hs (graded P B hs (E.graded rfl)))).PeterWeyl

def quaternionData {m : ℕ} {Q : Form (Fin m) true}
    (E : Basis P.factors.chart Q) (a : E.Actions (sections P))
    (hs : P.s = .Dstar) : Prop :=
  let G := E.chart a (rank P E hs)
  let B := E.model (G := G) rfl
  ∃ h : Regular G,
    (G.columns (direction P B (.inr (.inr hs)) h (directions P B (E.balanced rfl)))
      (quaternionic P G)).PeterWeyl

def Data : Prop :=
  (∃ (hs : P.s = .C ∨ P.s = .M) (m : ℕ) (Q : Form (Fin m) false)
    (E : Basis P.factors.chart Q) (a : E.Actions (sections P)), compactData P E a hs) ∨
  (∃ (hs : P.s = .Dstar) (m : ℕ) (Q : Form (Fin m) true)
    (E : Basis P.factors.chart Q) (a : E.Actions (sections P)), quaternionData P E a hs)

theorem blocks (h : Data P) : SiegelBlock.Data P := by
  rcases h with ⟨hs,m,Q,E,a,h,H⟩|⟨hs,m,Q,E,a,h,H⟩
  · exact .inl ⟨hs,m,Q,E.chart a (rank P E hs),E.model rfl,h,E.balanced rfl,E.graded rfl,H⟩
  exact .inr ⟨hs,m,Q,E.chart a (rank P E hs),E.model rfl,h,E.balanced rfl,H⟩

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelBlock.transitions P (blocks P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelBlock.bounds P (blocks P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelBlock.rallis P (blocks P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelBlock.exact_length P (blocks P h) c j r

end BMSZ.Theory.SiegelWitt
