import CombUnipotent.Theory.SiegelCompactDerivative

/-! # Real projection to the compact Lie algebra in arbitrary rank -/

noncomputable section

namespace BMSZ.Theory.SiegelCompact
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
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff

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

def skew (Q : Form ι b) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (2:ℂ)⁻¹ • (LinearMap.id - Q.sharp)

theorem skew_apply (Q : Form ι b) (X) :
    skew Q X = (2:ℂ)⁻¹ • (X - Q.sharp X) := rfl

theorem is_skew (Q : Form ι b) (X) : Q.sharp (skew Q X) = - skew Q X := by
  rw [skew_apply,map_smul,map_sub,Q.square,← neg_sub X,smul_neg]

theorem skew_fixed {X : Matrix ι ι ℂ} (hs : Q.sharp X = -X) : skew Q X = X := by
  rw [skew_apply,hs,sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

def anti : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ where
  toFun X := (2:ℂ)⁻¹ • (X - Xᴴ)
  map_add' X Y := by
    rw [Matrix.conjTranspose_add,add_sub_add_comm,smul_add]
  map_smul' t X := by
    rw [Matrix.conjTranspose_smul,star_trivial,← smul_sub,smul_comm,RingHom.id_apply]

def projection (Q : Form ι b) : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
  anti.comp ((skew Q).restrictScalars ℝ)

theorem projection_apply (Q : Form ι b) (X) :
    projection Q X = (2:ℂ)⁻¹ • (skew Q X - (skew Q X)ᴴ) := rfl

theorem skew_projection (h : Q.Jᴴ = Q.T) (X) :
    Q.sharp (projection Q X) = -(projection Q X) := by
  rw [projection_apply,map_smul,map_sub,is_skew,← Q.conjugate h,is_skew,
    Matrix.conjTranspose_neg,neg_sub_neg,← neg_sub,smul_neg]

theorem real_projection (h : Q.Jᴴ = Q.T) (X) :
    Q.sharp (projection Q X) = (projection Q X)ᴴ := by
  rw [skew_projection h,projection_apply,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  simp only [star_inv₀,star_ofNat,← smul_neg,neg_sub]

theorem fixed {X : Matrix ι ι ℂ} (hr : Q.sharp X = Xᴴ) (hs : Q.sharp X = -X) :
    projection Q X = X ∧ projection Q (Complex.I • X) = 0 := by
  constructor
  · rw [projection_apply,skew_fixed hs,← hr,hs,sub_neg_eq_add,← two_smul ℂ,
      inv_smul_smul₀ two_ne_zero]
  rw [projection_apply,map_smul,skew_fixed hs,Matrix.conjTranspose_smul,← hr,hs]
  simp

end BMSZ.Theory.SiegelCompact
