import CombUnipotent.Theory.SiegelOneSpectrum

/-! # The compact rows require only the type list and one Casimir vector -/

noncomputable section

namespace BMSZ.Theory.SiegelOne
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
  Spectrum T ∧ Weight T

def quaternion {m : ℕ} {Q : Form (Fin m) true}
    (E : SiegelWitt.Basis P.factors.chart Q) (a : E.Actions (sections P))
    (hs : P.s = .Dstar) : Prop :=
  let G := E.chart a (rank P E hs)
  let B := E.model (G := G) rfl
  let h : Regular G := regular E (P.family.phase P.factors.k).large
    (normalized P (.inr (.inr hs))) a _
  let T := (G.columns (direction P B (.inr (.inr hs)) h (directions P B (E.balanced rfl)))
      (SiegelGenerator.quaternionic P G))
  Spectrum T ∧ Weight T

def Data : Prop :=
  (∃ (hs : P.s = .C ∨ P.s = .M) (m : ℕ) (Q : Form (Fin m) false)
    (E : SiegelWitt.Basis P.factors.chart Q),
    ordinary P E (SiegelCompact.operators P E (hs.imp_right Or.inl)) hs) ∨
  (∃ (hs : P.s = .Dstar) (m : ℕ) (Q : Form (Fin m) true)
    (E : SiegelWitt.Basis P.factors.chart Q),
    quaternion P E (SiegelCompact.operators P E (.inr (.inr hs))) hs)


theorem compact (h : Data P) : SiegelCompact.Data P := by
  rcases h with ⟨hs,m,Q,E,H⟩|⟨hs,m,Q,E,H⟩
  · refine Or.inl ⟨hs,m,Q,E,?_⟩
    let a := SiegelCompact.operators P E (hs.imp_right Or.inl)
    let h := regular E (P.family.phase P.factors.k).large
      (SiegelGraph.normalized P (hs.imp_right Or.inl)) a (rank P E hs)
    exact peter E (E.chart a _) rfl h _ _ (orthogonal P E hs) H.1 H.2
  refine Or.inr ⟨hs,m,Q,E,?_⟩
  let a := SiegelCompact.operators P E (.inr (.inr hs))
  let h := regular E (P.family.phase P.factors.k).large
    (SiegelGraph.normalized P (.inr (.inr hs))) a (rank P E hs)
  exact peter E (E.chart a _) rfl h _ _ (quaternionic P E hs) H.1 H.2

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelCompact.transitions P (compact P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelCompact.bounds P (compact P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelCompact.rallis P (compact P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelCompact.exact_length P (compact P h) c j r

end BMSZ.Theory.SiegelOne
