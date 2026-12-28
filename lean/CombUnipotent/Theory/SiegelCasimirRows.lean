import CombUnipotent.Theory.SiegelCasimirTransition

/-! # The connected compact criterion for the three actual rows -/

noncomputable section

namespace BMSZ.Theory.SiegelCasimir
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem)
open GoodIntegral.OscillatorChoice.Rallis


/-- A single component, as in the compact picture on the
quaternionic unitary group. -/
def connected {R : ClassicalGroup} (L : Sections R) : Components L 1 where
  proj := 1
  swap := 0
  left := fun _ _ _ ↦ rfl
  right := fun _ _ _ ↦ (map_zero _).symm
  disjoint := fun _ ↦ rfl
  resolve := fun _ ↦ add_zero _
  inverse := .inl rfl

def Data : Prop :=
  let L := P.factors.series (SiegelFactors.first P.s)
  ((P.s = .C ∨ P.s = .M) ∧
    ∃ D : Components L (SiegelSteps.determinant P.R), ∃ A : Operators D false,
      Nonempty (Compact A (P.xs.sum/2))) ∨
  (P.s = .Dstar ∧ ∃ A : Operators (connected L) true,
    Nonempty (Compact A (P.xs.sum/2)))

theorem transitions (h : Data P) : SiegelSteps.Transitions P := by
  rcases h with ⟨hs,D,A,⟨H⟩⟩|⟨hs,A,⟨H⟩⟩
  · exact .inl ⟨hs,⟨H.localTypes⟩⟩
  exact .inr ⟨hs,⟨H.localTypes⟩⟩

theorem bounds (h : Data P) : SiegelLength.Bounds P :=
  SiegelSteps.bounds P (transitions P h)

theorem rallis (h : Data P) (c : CW.ClosedRange) : P.Rallis :=
  SiegelSteps.rallis P (transitions P h) c

theorem exact_length (h : Data P) (c : CW.ClosedRange) (i : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series i).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ i) ≤ r :=
  SiegelSteps.exact_length P i (transitions P h) c r

end BMSZ.Theory.SiegelCasimir
