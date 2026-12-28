import CombUnipotent.Theory.SiegelPrincipalWordEigen

/-! # A compact type list in a paired weight basis suffices -/

noncomputable section

namespace BMSZ.Theory.SiegelPrincipalWord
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

def ordinary {m : ℕ} {Q : Form (Fin m) false}
    (E : SiegelWitt.Basis P.factors.chart Q) (a : E.Actions (sections P))
    (hs : P.s = .C ∨ P.s = .M) : Prop :=
  let G := E.chart a (rank P E hs)
  let B := E.model (G := G) rfl
  let h : Regular G := regular E (P.family.phase P.factors.k).large
    (normalized P (hs.imp_right Or.inl)) a _
  let T := (G.columns (direction P B (hs.imp_right Or.inl) h (directions P B (E.balanced rfl)))
      (SiegelGenerator.orthogonal P G hs (SiegelGraph.graded P B hs (E.graded rfl))))
  Paired Q ∧ SiegelOne.Spectrum T

def quaternion {m : ℕ} {Q : Form (Fin m) true}
    (E : SiegelWitt.Basis P.factors.chart Q) (a : E.Actions (sections P))
    (hs : P.s = .Dstar) : Prop :=
  let G := E.chart a (rank P E hs)
  let B := E.model (G := G) rfl
  let h : Regular G := regular E (P.family.phase P.factors.k).large
    (normalized P (.inr (.inr hs))) a _
  let T := (G.columns (direction P B (.inr (.inr hs)) h (directions P B (E.balanced rfl)))
      (SiegelGenerator.quaternionic P G))
  Paired Q ∧ SiegelOne.Spectrum T

def Data : Prop :=
  (∃ (hs : P.s = .C ∨ P.s = .M) (m : ℕ) (Q : Form (Fin m) false)
    (E : SiegelWitt.Basis P.factors.chart Q),
    ordinary P E (SiegelCompact.operators P E (hs.imp_right Or.inl)) hs) ∨
  (∃ (hs : P.s = .Dstar) (m : ℕ) (Q : Form (Fin m) true)
    (E : SiegelWitt.Basis P.factors.chart Q),
    quaternion P E (SiegelCompact.operators P E (.inr (.inr hs))) hs)



theorem dimension {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
    (E : SiegelWitt.Basis P.factors.chart Q) : 0 < m := by
  have h₁ : finrank ℂ P.factors.chart.frame.native.X = m := by
    rw [← E.e.finrank_eq,finrank_pi,Fintype.card_fin]
  have h₂ := P.factors.chart.frame.native.dim_X
  have h₃ := SiegelLength.positive P
  omega

theorem spectrum (h : Data P) : SiegelOne.Data P := by
  rcases h with ⟨hs,m,Q,E,H⟩|⟨hs,m,Q,E,H⟩
  · refine Or.inl ⟨hs,m,Q,E,H.2,?_⟩
    let a := SiegelCompact.operators P E (hs.imp_right Or.inl)
    exact weight E a (rank P E hs) _ _ (dimension P E) H.1
      ⟨determinant_square P.R,.inr (SiegelTranslate.component E)⟩
  refine Or.inr ⟨hs,m,Q,E,H.2,?_⟩
  let a := SiegelCompact.operators P E (.inr (.inr hs))
  exact weight E a (rank P E hs) _ _ (dimension P E) H.1
    ⟨fun k ↦ by simp,.inl rfl⟩

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelOne.transitions P (spectrum P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelOne.bounds P (spectrum P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelOne.rallis P (spectrum P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelOne.exact_length P (spectrum P h) c j r

end BMSZ.Theory.SiegelPrincipalWord
