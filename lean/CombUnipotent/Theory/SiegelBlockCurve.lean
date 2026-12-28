import CombUnipotent.Theory.SiegelBlockReal

/-! # Actual off-diagonal curves and differentiability in the scalar sections -/

noncomputable section

namespace BMSZ.Theory.SiegelBlock
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

open Analysis.Polar.Lie GoodDirections GoodIntegral.Directional
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open scoped Matrix.Norms.Operator
open SiegelLength


namespace Balanced
variable {G : Chart S Q n} {B : Model G} (h : Balanced B)
  (a : R.CoverData) (hψ : Continuous ψ)

def curve (Y : Matrix ι ι ℂ) (hc : Q.sharp Y = Yᴴ) : B.Curve Y where
  p := GoodDirections.axis a (h.element Y hc)
  start := (GoodDirections.direction a (h.element Y hc)).zero
  cont := (GoodDirections.direction a (h.element Y hc)).cont
  up w r := by
    rw [Matrix.neg_mulVec,Pi.neg_apply,← h.top Y w]
    exact inverse_entry a (h.element Y hc) ((LinearMap.proj r).comp B.top) w
  down w r := by
    rw [Matrix.neg_mulVec,Pi.neg_apply,← h.bottom Y w]
    exact inverse_entry a (h.element Y hc) ((LinearMap.proj r).comp B.bottom) w
  weak := by
    obtain ⟨p⟩ := native_multiplication u
    exact induced_first S p hψ _ (GoodDirections.direction a (h.element Y hc))

include h a hψ in
theorem directions : B.RealDirections :=
  fun Y hc ↦ ⟨h.curve a hψ Y hc⟩

end Balanced

end BMSZ.Theory.SiegelBlock
