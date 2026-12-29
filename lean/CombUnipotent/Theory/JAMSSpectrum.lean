import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! # The metric identity in a spectral basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix
open scoped ComplexConjugate

theorem reciprocal_powers (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a * b = 1) :
    Real.exp (t * Real.log a) * Real.exp (t * Real.log b) = 1 := by
  rw [← Real.exp_add, ← mul_add, ← Real.log_mul ha.ne' hb.ne', h, Real.log_one, mul_zero, Real.exp_zero]

theorem pair_reciprocal (a b : ℝ) (z : ℂ) (h : (a : ℂ) * z * (b : ℂ) = z) (hz : z ≠ 0) :
    a * b = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_one]
  apply mul_right_cancel₀ hz
  calc
    ((a : ℂ) * (b : ℂ)) * z = (a : ℂ) * z * (b : ℂ) := by ring
    _ = z := h
    _ = 1 * z := by simp

theorem preserving_det_square {ι : Type} [Fintype ι] [DecidableEq ι] (A J : Matrix ι ι ℂ)
    (h : A * J * A = J) (hj : J * J = 1) :
    A.det ^ 2 = 1 := by
  have hdet : A.det * J.det * A.det = J.det := by
    simpa [Matrix.det_mul] using
      congrArg (fun M : Matrix ι ι ℂ => M.det) h
  have hjdet : J.det * J.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using
      congrArg (fun M : Matrix ι ι ℂ => M.det) hj
  have hJ : J.det ≠ 0 := by
    intro hJ0
    rw [hJ0] at hjdet
    simp at hjdet
  apply mul_right_cancel₀ hJ
  calc
    A.det ^ 2 * J.det = A.det * J.det * A.det := by ring
    _ = J.det := hdet
    _ = 1 * J.det := by ring

theorem unitary_from_half {ι : Type} [Fintype ι] [DecidableEq ι] (A D : Matrix ι ι ℂ)
    (hd : Dᴴ = D) (hh : D * D * (Aᴴ * A) = 1) (hc : D * (Aᴴ * A) = Aᴴ * A * D) :
    (A * D)ᴴ * (A * D) = 1 := by
  rw [Matrix.conjTranspose_mul, hd]
  calc
    (D * Aᴴ) * (A * D) = D * ((Aᴴ * A) * D) := by noncomm_ring
    _ = D * (D * (Aᴴ * A)) := by rw [← hc]
    _ = 1 := by rw [← Matrix.mul_assoc, hh]

end BMSZ.Theory.Paper.JAMS.PolarPath
