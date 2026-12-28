import CombUnipotent.Theory.SiegelRotationRegular

/-! # Only compact operators and spectral statements remain in the graph criterion -/

noncomputable section

namespace BMSZ.Theory.SiegelRotation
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
  (G.columns (direction P B (hs.imp_right Or.inl) h (directions P B (E.balanced rfl)))
      (SiegelGenerator.orthogonal P G hs (SiegelGraph.graded P B hs (E.graded rfl)))).PeterWeyl

def quaternion {m : ℕ} {Q : Form (Fin m) true}
    (E : SiegelWitt.Basis P.factors.chart Q) (a : E.Actions (sections P))
    (hs : P.s = .Dstar) : Prop :=
  let G := E.chart a (rank P E hs)
  let B := E.model (G := G) rfl
  let h : Regular G := regular E (P.family.phase P.factors.k).large
    (normalized P (.inr (.inr hs))) a _
  (G.columns (direction P B (.inr (.inr hs)) h (directions P B (E.balanced rfl)))
      (quaternionic P G)).PeterWeyl

theorem ordinary_rows {m : ℕ} {Q : Form (Fin m) false}
    (E : SiegelWitt.Basis P.factors.chart Q) (a : E.Actions (sections P))
    (hs : P.s = .C ∨ P.s = .M) (h : ordinary P E a hs) : SiegelWitt.Data P :=
  .inl ⟨hs,m,Q,E,a,regular E (P.family.phase P.factors.k).large
    (normalized P (hs.imp_right Or.inl)) a _,h⟩

theorem quaternion_rows {m : ℕ} {Q : Form (Fin m) true}
    (E : SiegelWitt.Basis P.factors.chart Q) (a : E.Actions (sections P))
    (hs : P.s = .Dstar) (h : quaternion P E a hs) : SiegelWitt.Data P :=
  .inr ⟨hs,m,Q,E,a,regular E (P.family.phase P.factors.k).large
    (normalized P (.inr (.inr hs))) a _,h⟩

end BMSZ.Theory.SiegelRotation
