import CombUnipotent.Theory.SiegelGraphFrame

/-! # Both moving blocks in the actual induced model -/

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

/-- The graph chart in the fixed compact section model. The
normalization chooses unit volume on the lower block at compact
points. -/
structure Model (G : Chart S Q n) extends Frame u ι where
  graph : ∀ a : R.native.K, toFrame.block top a.val = G.Z a * toFrame.block bottom a.val
  volume : ∀ a : R.native.K, ‖(toFrame.block bottom a.val).det‖ = 1

namespace Model
variable {G : Chart S Q n} (B : Model G)

def move (T : R.V →ₗ[ℂ] (ι → ℂ)) (a : R.native.K) (g : R.G) :=
  B.block T (a.val * g) * (B.block B.bottom a.val)⁻¹

theorem invertible (a : R.native.K) : IsUnit (B.block B.bottom a.val).det :=
  isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp ((B.volume a).trans_ne one_ne_zero))

theorem lower (a : R.native.K) : B.move B.bottom a 1 = 1 := by
  rw [move,mul_one,Matrix.mul_nonsing_inv _ (B.invertible a)]

theorem upper (a : R.native.K) : B.move B.top a 1 = G.Z a := by
  rw [move,mul_one,B.graph,mul_assoc,Matrix.mul_nonsing_inv _ (B.invertible a),mul_one]

theorem ratio {a c : R.native.K} {g : R.G} {p : u.frame.native.large}
    (he : a.val * g = p.val * c.val) :
    B.move B.top a g = G.Z c * B.move B.bottom a g := by
  rw [move,move,he,B.toFrame.product,B.toFrame.product,B.graph]
  simp only [mul_assoc]

theorem jacobian {a c : R.native.K} {g : R.G} {p : u.frame.native.large}
    (he : a.val * g = p.val * c.val) :
    ‖(B.move B.bottom a g).det‖ * ‖(plane u.frame.native).det p‖ = 1 := by
  rw [move,he,B.toFrame.product,Matrix.det_mul,Matrix.det_mul,B.toFrame.det,Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv,norm_mul,norm_mul,norm_inv,B.volume,B.volume,inv_one,one_mul,mul_one]
  let d : u.frame.native.large →* ℂ := (plane u.frame.native).det
  change ‖d p⁻¹‖ * ‖d p‖ = 1
  rw [← norm_mul,← map_mul,inv_mul_cancel,map_one,norm_one]

end Model

end BMSZ.Theory.SiegelGraph
