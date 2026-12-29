import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A homogeneous minor at infinity and the line through the given parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Polynomial Matrix

namespace Columns

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Change between the charts at (0,1) and (1,0). The row degrees are
those of the filtered basis and the column degrees are those of the
homogeneous lifts. -/
def Scaled (r d : ι → ℕ) (D P : Matrix ι ι ℂ[X]) : Prop :=
  ∀ u : ℂ, u ≠ 0 → ∀ i j, u ^ r i * (D i j).eval u = (P i j).eval u⁻¹ * u ^ d j

theorem scaling_matrix {r d : ι → ℕ} {D P : Matrix ι ι ℂ[X]} (h : Scaled r d D P)
    {u : ℂ} (hu : u ≠ 0) :
    diagonal (fun i ↦ u ^ r i) * (evalRingHom u).mapMatrix D =
      (evalRingHom u⁻¹).mapMatrix P * diagonal (fun i ↦ u ^ d i) := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  exact h u hu i j

theorem minor_ne_zero {r d : ι → ℕ} {D P : Matrix ι ι ℂ[X]} (h : Scaled r d D P)
    (h0 : D.det.eval 0 ≠ 0) : P.det ≠ 0 := by
  have hD : D.det ≠ 0 := fun e ↦ h0 (by rw [e,eval_zero])
  intro he
  apply mul_ne_zero (X_ne_zero (R := ℂ)) hD
  apply Polynomial.funext
  intro u
  rw [eval_mul,eval_X,eval_zero]
  by_cases hu : u = 0
  · rw [hu,zero_mul]
  have e := congrArg Matrix.det (scaling_matrix h hu)
  rw [det_mul,det_mul,det_diagonal,← RingHom.map_det,← RingHom.map_det,
    he,map_zero,zero_mul] at e
  have hn : ∏ i, u ^ r i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hu
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp e).resolve_left hn)

end Columns
end BMSZ.Theory.LeviExtension
