import CombUnipotent.Theory.SiegelBoundaryTwist

/-! # A quaternionic stabilizer has trivial phase on the positive grade -/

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

theorem star_block (hc : s = .Cstar) (t : p.large) (ht : t.val ∈ R.native.K) :
    gradeDet R.native.defining t.val = 1 := by
  have hs : gradeDet R.native.defining t.val ^ 2 = 1 :=
    grade_square (nativeFrame p) (keeps p t) ht
  have he : gradeDet R.native.defining t.val = SiegelCharacter.determinant p t :=
    ((nativeFrame p).det (keeps p t) ht).trans (SiegelDistribution.block_det p t)
  have hp : (‖SiegelCharacter.determinant p t‖ : ℂ) = SiegelCharacter.determinant p t :=
    p.siegel.quaternionic_det p.paper (p.quaternionic (.inl hc)) _ (p.siegel.topUnit t).isUnit
  rcases sq_eq_one_iff.mp hs with h|h
  · exact h
  rw [← he,h,norm_neg,norm_one,Complex.ofReal_one] at hp
  norm_num at hp

variable {S : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  (ph : d.Phases)
include ph

theorem star_phase (hc : s = .Cstar) (t : p.large) :
    SiegelSeed.phase d (nativeFrame p) t.val = 1 := by
  apply phase_trivial d _ ph _ (keeps p t)
  intro g hk hx
  have hr := SiegelRankOne.large hc i F
  have he : gradeDet R.native.defining g = 1 :=
    star_block p hc ⟨g,(p.parabolic g).mpr hx⟩ hk
  rw [compact_value d ph hk,ph.large.standard.line.det (.inr hr) g hk,he,one_zpow]

end BMSZ.Theory.SiegelBoundary
