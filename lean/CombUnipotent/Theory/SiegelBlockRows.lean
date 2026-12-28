import CombUnipotent.Theory.SiegelBlockCurve

/-! # The three real graph models require only fixed coordinate identities -/

noncomputable section

namespace BMSZ.Theory.SiegelBlock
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

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)

theorem directions {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
    {G : Chart (sections P) Q (P.xs.sum/2)} (B : Model G) (a : Balanced B) :
    B.RealDirections :=
  a.directions (P.family.phase P.factors.k).large
    (P.factors.natural (SiegelFactors.first P.s)).continuous

def Data : Prop :=
  (∃ (hs : P.s = .C ∨ P.s = .M) (m : ℕ) (Q : Form (Fin m) false)
    (G : Chart (sections P) Q (P.xs.sum/2)) (B : Model G) (h : Regular G)
    (a : Balanced B) (hg : B.Graded),
      (G.columns (direction P B (hs.imp_right Or.inl) h (directions P B a))
        (orthogonal P G hs (graded P B hs hg))).PeterWeyl) ∨
  (∃ (hs : P.s = .Dstar) (m : ℕ) (Q : Form (Fin m) true)
    (G : Chart (sections P) Q (P.xs.sum/2)) (B : Model G) (h : Regular G)
    (a : Balanced B),
      (G.columns (direction P B (.inr (.inr hs)) h (directions P B a)) (quaternionic P G)).PeterWeyl)

theorem graph (h : Data P) : SiegelGraph.Data P := by
  rcases h with ⟨hs,m,Q,G,B,h,a,hg,H⟩|⟨hs,m,Q,G,B,h,a,H⟩
  · exact .inl ⟨hs,m,Q,G,B,h,directions P B a,hg,H⟩
  exact .inr ⟨hs,m,Q,G,B,h,directions P B a,H⟩

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelGraph.transitions P (graph P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelGraph.bounds P (graph P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelGraph.rallis P (graph P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelGraph.exact_length P (graph P h) c j r

end BMSZ.Theory.SiegelBlock
