import CombUnipotent.Theory.SiegelBoundaryOrdinary

/-! # The row character and the positive modular factor -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {i : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F i m₀ Z)

theorem normalized (j : Cases s xs) (t : p.large) :
    p.char (row p j) t = row p j t * ‖p.char (row p j) t‖ := by
  have hu : ‖row p j t‖ = 1 := unit _ _ _
  rw [NativePlane.char,p.forms.induce_apply _ _ _ p.paper,norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),hu]
  simp [mul_comm]

theorem unit_weights (hs : s = .C ∨ s = .M) {ψ : p.large →* ℂ}
    (hψ : p.Natural ψ) (t : p.large) : ψ t = (‖ψ t‖ : ℂ) := by
  have he : ψ t = 1 := by
    rcases hs with rfl|rfl <;> exact hψ.power t
  rw [he,norm_one,Complex.ofReal_one]

end BMSZ.Theory.SiegelBoundary
