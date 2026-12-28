import CombUnipotent.Theory.SiegelLengthSignature

/-! # The actual parabolic, its genuine character and the reciprocal block -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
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

def plane : Plane R where
  frame := nativeFrame p
  P := p.large
  stabilizes := p.parabolic
  det := SiegelCharacter.determinant p
  determinant := SiegelDistribution.block_det p

theorem character {ψ : p.large →* ℂ} (hψ : p.Natural ψ) : (plane p).Character s ψ := by
  refine ⟨hψ.continuous,hψ.genuine,fun t ↦ ?_⟩
  change p.large at t
  cases s with
  | B | D | C | M => exact hψ.power t
  | Cstar =>
    change ψ t ^ 2 = SiegelCharacter.determinant p t
    rw [SiegelCharacter.quaternion_root p rfl hψ,p.siegel.root_square p.paper
      (p.quaternionic (.inl rfl))]
    rfl
  | Dstar =>
    change ψ t ^ 2 = (SiegelCharacter.determinant p t)⁻¹
    rw [SiegelCharacter.quaternion_inverse p rfl hψ,reciprocal_apply,inv_pow,
      p.siegel.root_square p.paper (p.quaternionic (.inr rfl))]
    rfl

end BMSZ.Theory.SiegelLength
