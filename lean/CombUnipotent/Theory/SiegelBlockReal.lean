import CombUnipotent.Theory.SiegelBlockSplit

/-! # Off-diagonal infinitesimal isometries for both real forms -/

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


theorem bilinear (Q : Form ι b) (Y : Matrix ι ι ℂ) (x y : ι → ℂ) :
    Y *ᵥ x ⬝ᵥ Q.J *ᵥ y = x ⬝ᵥ Q.J *ᵥ Q.sharp Y *ᵥ y := by
  have he : Y *ᵥ x = x ᵥ* Yᵀ := by rw [← Matrix.mulVec_transpose,Matrix.transpose_transpose]
  rw [he,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Q.value,← mul_assoc,← mul_assoc,Q.right,one_mul]

omit [DecidableEq ι] in
theorem hermitian (Y : Matrix ι ι ℂ) (x y : ι → ℂ) :
    Y *ᵥ x ⬝ᵥ star y = x ⬝ᵥ star (Yᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,dotProduct_comm,
    Matrix.dotProduct_mulVec,dotProduct_comm]

namespace Balanced
variable {G : Chart S Q n} {B : Model G} (h : Balanced B)
variable (Y : Matrix ι ι ℂ)

theorem skew (v w : R.V) :
    R.space.B (h.off Y v) w + R.space.B v (h.off Y w) = 0 := by
  simp only [h.bilinear,h.top,h.bottom,SiegelBlock.bilinear,Q.square]
  ring

theorem skew_real (hc : Q.sharp Y = Yᴴ) (v w : R.V) :
    R.space.B (h.off Y v) (R.space.J w) + R.space.B v (R.space.J (h.off Y w)) = 0 := by
  simp only [h.hermitian,h.top,h.bottom,SiegelBlock.hermitian,hc,Matrix.conjTranspose_conjTranspose]
  ring

theorem commutes (hc : Q.sharp Y = Yᴴ) (w : R.V) :
    R.space.J (h.off Y w) = h.off Y (R.space.J w) := by
  apply sub_eq_zero.mp
  apply separates
  intro v
  rw [map_sub,sub_eq_zero]
  exact add_left_cancel ((h.skew_real Y hc v w).trans (h.skew Y v (R.space.J w)).symm)

def element (hc : Q.sharp Y = Yᴴ) : real R.space :=
  ⟨h.off Y,h.skew Y,h.commutes Y hc⟩

end Balanced

end BMSZ.Theory.SiegelBlock
