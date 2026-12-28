import CombUnipotent.Theory.SiegelMinorRows

/-! # Symmetric and alternating transpose in the two standard representations -/

noncomputable section

namespace BMSZ.Theory.SiegelGenerator
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem sign_square (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

/-- A nondegenerate symmetric or alternating bilinear form in a fixed basis. -/
structure Form (ι : Type) [Fintype ι] [DecidableEq ι] (b : Bool) where
  J : Matrix ι ι ℂ
  T : Matrix ι ι ℂ
  left : T * J = 1
  right : J * T = 1
  symmetry : Jᵀ = sign b • J

namespace Form
variable (F : Form ι b)

theorem inverse_symmetry : F.Tᵀ = sign b • F.T := by
  have he := congrArg Matrix.transpose F.right
  rw [Matrix.transpose_mul,F.symmetry,Matrix.mul_smul,Matrix.transpose_one] at he
  have h := congrArg (fun m ↦ sign b • m * F.T) he
  simpa only [smul_smul,sign_square,one_smul,mul_assoc,F.right,mul_one,Matrix.smul_mul,
    one_mul] using h

def sharp : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun v := F.T * vᵀ * F.J
  map_add' v w := by rw [Matrix.transpose_add,mul_add,add_mul]
  map_smul' c v := by
    rw [Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem value (v) : F.sharp v = F.T * vᵀ * F.J := rfl

theorem reverse (v w) : F.sharp (v*w) = F.sharp w * F.sharp v := by
  simp only [F.value,Matrix.transpose_mul,mul_assoc]
  rw [← mul_assoc F.J F.T,F.right,one_mul]

theorem square (v) : F.sharp (F.sharp v) = v := by
  rw [F.value,F.value,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    F.symmetry,F.inverse_symmetry]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,sign_square,one_smul,mul_assoc,
    F.left,mul_one]
  rw [← mul_assoc,F.left,one_mul]

theorem trace (v) : (F.sharp v).trace = v.trace := by
  rw [F.value,Matrix.trace_mul_cycle,F.right,one_mul,Matrix.trace_transpose]

theorem adjoint (v w) : (v * F.sharp w).trace = (F.sharp v * w).trace := by
  rw [← F.trace (v * F.sharp w),F.reverse,F.square,Matrix.trace_mul_comm]

def root (i j : ι) : Matrix ι ι ℂ := Matrix.single i j 1 - F.sharp (Matrix.single i j 1)

theorem skew (i j) : F.sharp (F.root i j) = -F.root i j := by
  rw [root,map_sub,F.square,neg_sub]

end Form

end BMSZ.Theory.SiegelGenerator
