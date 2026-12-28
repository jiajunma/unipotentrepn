import CombUnipotent.Theory.SiegelMinorCompact

/-! # The highest-vector criterion in the three actual compact pictures -/

noncomputable section

namespace BMSZ.Theory.SiegelMinor
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)

/-- The same standard columns and the given normalized compact
realization are used throughout. -/
def Data : Prop :=
  let B := P.factors.normalized (SiegelFactors.first P.s)
  (∃ hs : P.s = .C ∨ P.s = .M, ∃ A : Operators (SiegelComponent.split P hs) false,
    ∃ G : Columns B A (P.xs.sum/2), G.PeterWeyl) ∨
  (P.s = .Dstar ∧ ∃ A : Operators (connected (SiegelResidual.factor P.factors)) true,
    ∃ G : Columns B A (P.xs.sum/2), G.PeterWeyl)

theorem casimir (h : Data P) : SiegelCasimir.Data P := by
  rcases h with ⟨hs,A,G,H⟩|⟨hs,A,G,H⟩
  · exact SiegelComponent.casimir P hs ⟨A,⟨G.compact H⟩⟩
  exact Or.inr ⟨hs,A,⟨G.compact H⟩⟩

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelCasimir.transitions P (casimir P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelSteps.bounds P (transitions P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelSteps.rallis P (transitions P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelSteps.exact_length P j (transitions P h) c r

end BMSZ.Theory.SiegelMinor
