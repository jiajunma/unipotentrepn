import CombUnipotent.Theory.SiegelGeneratorColumns

/-! # The infinitesimal criterion for the three classical rows -/

noncomputable section

namespace BMSZ.Theory.SiegelGenerator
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

abbrev sections := P.factors.normalized (SiegelFactors.first P.s)

theorem orthogonal {m : ℕ} {Q : Form (Fin m) false}
    (G : Chart (sections P) Q (P.xs.sum/2)) (hs : P.s = .C ∨ P.s = .M)
    (hz : ∀ a, G.Z (a * SiegelComponent.grading P.R) = - G.Z a) :
    G.Branch (SiegelComponent.split P hs) := by
  refine Or.inr ⟨_,(SiegelComponent.interchange P hs).center,?_,hz⟩
  exact fun _ _ ↦ SiegelBarrier.shift _ _ _ _

theorem quaternionic {m : ℕ} {Q : Form (Fin m) true}
    (G : Chart (sections P) Q (P.xs.sum/2)) :
    G.Branch (connected (factor P.factors)) := Or.inl rfl

/-- Peter-Weyl on the compact component and the action on actual
real compact and noncompact directions, with all numerical factors fixed. -/
def Data : Prop :=
  (∃ (hs : P.s = .C ∨ P.s = .M) (m : ℕ) (Q : Form (Fin m) false)
    (G : Chart (sections P) Q (P.xs.sum/2)) (d : G.Derivatives)
    (hz : ∀ a, G.Z (a * SiegelComponent.grading P.R) = - G.Z a),
      (G.columns d (orthogonal P G hs hz)).PeterWeyl) ∨
  (P.s = .Dstar ∧ ∃ (m : ℕ) (Q : Form (Fin m) true)
    (G : Chart (sections P) Q (P.xs.sum/2)) (d : G.Derivatives),
      (G.columns d (quaternionic P G)).PeterWeyl)

theorem minors (h : Data P) : SiegelMinor.Data P := by
  rcases h with ⟨hs,m,Q,G,d,hz,H⟩|⟨hs,m,Q,G,d,H⟩
  · exact Or.inl ⟨hs,_,G.columns d (orthogonal P G hs hz),H⟩
  exact Or.inr ⟨hs,_,G.columns d (quaternionic P G),H⟩

theorem transitions (h : Data P) : SiegelSteps.Transitions P :=
  SiegelMinor.transitions P (minors P h)

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelMinor.bounds P (minors P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelMinor.rallis P (minors P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (j : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r :=
  SiegelMinor.exact_length P (minors P h) c j r

end BMSZ.Theory.SiegelGenerator
