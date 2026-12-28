import CombUnipotent.Theory.SiegelGraphGrading

/-! # The graph model supplies the noncompact real derivatives in all three rows -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)

theorem normalized (hs : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar) :
    Model.Normalized (sections P) (P.xs.sum/2) :=
  SiegelSteps.value P (SiegelFactors.first P.s) hs

theorem direction {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
    {G : Chart (sections P) Q (P.xs.sum/2)} (B : Model G)
    (hs : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar) (h : Regular G)
    (d : B.RealDirections) : G.Derivatives := B.derivatives (normalized P hs) h d

theorem graded {m : ℕ} {Q : Form (Fin m) false}
    {G : Chart (sections P) Q (P.xs.sum/2)} (B : Model G)
    (hs : P.s = .C ∨ P.s = .M) (hg : B.Graded) :
    ∀ a, G.Z (a * SiegelComponent.grading P.R) = -G.Z a :=
  B.opposite hg (P.family.phase P.factors.k).large (SiegelDeterminant.signs P hs P.factors.k).2

def Data : Prop :=
  (∃ (hs : P.s = .C ∨ P.s = .M) (m : ℕ) (Q : Form (Fin m) false)
    (G : Chart (sections P) Q (P.xs.sum/2)) (B : Model G) (h : Regular G)
    (d : B.RealDirections) (hg : B.Graded),
      (G.columns (direction P B (hs.imp_right Or.inl) h d)
        (orthogonal P G hs (graded P B hs hg))).PeterWeyl) ∨
  (∃ (hs : P.s = .Dstar) (m : ℕ) (Q : Form (Fin m) true)
    (G : Chart (sections P) Q (P.xs.sum/2)) (B : Model G) (h : Regular G)
    (d : B.RealDirections),
      (G.columns (direction P B (.inr (.inr hs)) h d) (quaternionic P G)).PeterWeyl)

theorem infinitesimal (h : Data P) : SiegelGenerator.Data P := by
  rcases h with ⟨hs,m,Q,G,B,h,d,hg,H⟩|⟨hs,m,Q,G,B,h,d,H⟩
  · exact .inl ⟨hs,m,Q,G,direction P B (hs.imp_right Or.inl) h d,graded P B hs hg,H⟩
  exact .inr ⟨hs,m,Q,G,direction P B (.inr (.inr hs)) h d,H⟩

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelGenerator.transitions P (infinitesimal P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelGenerator.bounds P (infinitesimal P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelGenerator.rallis P (infinitesimal P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelGenerator.exact_length P (infinitesimal P h) c j r

end BMSZ.Theory.SiegelGraph
