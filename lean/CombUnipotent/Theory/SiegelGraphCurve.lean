import CombUnipotent.Theory.SiegelGraphEvaluation
import CombUnipotent.Theory.SiegelGraphRegular

/-! # Real off-diagonal paths in the defining representation -/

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

open SiegelLength

namespace Model
variable {G : Chart S Q n} (B : Model G)

/-- The inverse path has the off-diagonal tangent with blocks
$-Y,-Y^\sharp$. The last field is weak smoothness of the sections
and specifies no derivative value. -/
structure Curve (Y : Matrix ι ι ℂ) where
  p : ℝ → R.G
  start : p 0 = 1
  cont : Continuous p
  up : ∀ w r, HasDerivAt (fun t ↦ B.top ((rep R (p t)⁻¹).val w) r)
    ((-Y).mulVec (B.bottom w) r) 0
  down : ∀ w r, HasDerivAt (fun t ↦ B.bottom ((rep R (p t)⁻¹).val w) r)
    ((-Q.sharp Y).mulVec (B.top w) r) 0
  weak : ∀ v, ∃ w, ∀ f : L.X →L[ℂ] ℂ,
    HasDerivAt (fun t ↦ f (L.τ (p t) v)) (f w) 0

variable {Y : Matrix ι ι ℂ} (c : B.Curve Y) (a : R.native.K)

theorem block_derivative {T U : R.V →ₗ[ℂ] (ι → ℂ)} {Y₀ : Matrix ι ι ℂ}
    (hd : ∀ w r, HasDerivAt (fun t ↦ T ((rep R (c.p t)⁻¹).val w) r)
      (Y₀.mulVec (U w) r) 0) :
    Tangent (fun t ↦ B.move T a (c.p t)) (Y₀ * B.move U a 1) := by
  have he : Tangent (fun t ↦ B.block T (a.val * c.p t)) (Y₀ * B.block U a.val) := by
    intro r j
    simp only [B.toFrame.entry,mul_inv_rev,map_mul,Matrix.mul_apply]
    exact hd ((rep R a.val⁻¹).val (B.basis (Pi.single j 1)).val) r
  have h := he.right (B.block B.bottom a.val)⁻¹
  rw [mul_assoc] at h
  simpa only [move,mul_one] using h

theorem top_derivative : Tangent (fun t ↦ B.move B.top a (c.p t)) (-Y) := by
  have he := B.block_derivative c a c.up
  rw [B.lower,mul_one] at he
  exact he

theorem bottom_derivative :
    Tangent (fun t ↦ B.move B.bottom a (c.p t)) (-(Q.sharp Y * G.Z a)) := by
  have he := B.block_derivative c a c.down
  rw [B.upper,neg_mul] at he
  exact he

theorem entrywise :
    Tangent (fun t ↦ B.move B.top a (c.p t) * (B.move B.bottom a (c.p t))⁻¹)
      (G.Z a * (Q.sharp Y * G.Z a - Q.sharp (G.Z a) * Y)) := by
  exact quotient ((congrArg (· * G.Z a) (G.compatible a)).trans (G.unitary a))
    (by rw [c.start,B.upper]) (by rw [c.start,B.lower]) (B.top_derivative c a)
    (B.bottom_derivative c a)

end Model

end BMSZ.Theory.SiegelGraph
