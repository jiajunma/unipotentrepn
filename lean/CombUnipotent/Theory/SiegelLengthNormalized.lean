import CombUnipotent.Theory.SiegelLengthNative

/-! # Recover the full modular factor before inserting the inducing character -/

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

theorem modulus (hn : 0 < R.sig.dim) (t : p.large) :
    p.char 1 t = ((‖SiegelCharacter.determinant p t‖ ^ NativePlane.power R.sig : ℝ) : ℂ) := by
  have h : p.forms.HasExponent p.space (p.splitCoordinates.middle p.space p.form)
      p.diagonal p.paper 1 0 := by
    intro a
    rw [MonoidHom.one_apply,norm_one,Real.rpow_zero]
  have he := p.induced_power h hn t
  rw [add_zero,← p.siegel_block] at he
  rw [SiegelCharacter.scalar_is_real p (by simp),he]
  rfl

theorem normalized (hn : 0 < R.sig.dim) (ψ : p.large →* ℂ) (t : p.large) :
    p.char ψ t = ((‖SiegelCharacter.determinant p t‖ ^ NativePlane.power R.sig : ℝ) : ℂ) *
      ψ t := by
  rw [← modulus p hn]
  exact DFunLike.congr_fun (show p.char ψ = p.char 1 * ψ by
    rw [← SiegelCharacter.twist,one_mul]) t

end BMSZ.Theory.SiegelLength
