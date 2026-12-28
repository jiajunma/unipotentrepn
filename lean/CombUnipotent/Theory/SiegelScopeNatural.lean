import CombUnipotent.Theory.SiegelLengthRealization

/-! # No extra characters are admitted on the actual parabolic -/

noncomputable section

namespace BMSZ.Theory.SiegelScope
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
open SiegelLength
variable {ψ : p.large →* ℂ}

/-- On the native plane, using the inverse determinant is exactly
the opposite-block formula in the paper. -/
theorem natural_iff : (plane p).Character s ψ ↔ p.Natural ψ := by
  refine ⟨fun h ↦ ⟨h.continuous,?_,h.genuine⟩,character p⟩
  cases s with
  | B | D | C | M => exact fun t ↦ h.power t
  | Cstar =>
    intro t
    rw [← p.siegel_block]
    exact h.power t
  | Dstar =>
    intro t
    rw [← p.opposite_square (p.quaternionic (.inr rfl)),reciprocal_apply,inv_pow,
      p.siegel.root_square p.paper (p.quaternionic (.inr rfl))]
    exact h.power t

theorem quartic (hs : s = .B) (hn : 0 < R.sig.dim)
    (h : (plane p).Character s ψ) (t : p.large) :
    ψ t ^ 2 = SiegelCharacter.sign p t :=
  SiegelLift.square p hs hn ((natural_iff p).mp h) t

theorem positive (hs : s = .Cstar) (h : (plane p).Character s ψ) (t : p.large) :
    ψ t = ((Real.sqrt ‖(plane p).det t‖ : ℝ) : ℂ) := by
  rw [SiegelCharacter.quaternion_root p hs ((natural_iff p).mp h)]
  rfl

theorem inverse (hs : s = .Dstar) (h : (plane p).Character s ψ) (t : p.large) :
    ψ t = ((Real.sqrt ‖(plane p).det t‖ : ℝ) : ℂ)⁻¹ := by
  rw [SiegelCharacter.quaternion_inverse p hs ((natural_iff p).mp h),reciprocal_apply]
  rfl

end BMSZ.Theory.SiegelScope
