import CombUnipotent.Theory.SiegelDistributionFormula

/-! # From the given parabolic to the distribution in the compact-picture argument -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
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

theorem block (t : p.large) :
    (nativeFrame p).block (keeps p t) = p.paper.complexBlock (p.siegel.A t) := by
  rw [p.siegel_block]
  exact LinearMap.ext fun x ↦ Subtype.ext (p.block_apply t x).symm

theorem block_det (t : p.large) :
    LinearMap.det ((nativeFrame p).block (keeps p t)) = SiegelCharacter.determinant p t :=
  congrArg LinearMap.det (block p t)

variable {S : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  {r κ : ℕ} (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)
  (χ : UnitaryCharacter R.G) (α : p.large →* ℂ)
include h ph

theorem distribution (eq : ∀ t : p.large,
    (χ.val t.val * SiegelSeed.phase d (nativeFrame p) t.val) *
      ((‖SiegelCharacter.determinant p t‖ ^ ((S.sig.dim : ℝ)/2) : ℝ) : ℂ) = α t) :
    Nonempty (SiegelFrobenius.Distribution d χ α) := by
  obtain ⟨k,a⟩ := aligned (nativeFrame p) d.D₀.howe d.D₀.basis
  refine ⟨evaluation k,detects k,invariant a h ph,?_⟩
  intro t v
  exact (twisted a χ (keeps p t) v).trans (congrArg (· * evaluation k v) (by
    rw [block_det p t,eq]))

end BMSZ.Theory.SiegelDistribution
