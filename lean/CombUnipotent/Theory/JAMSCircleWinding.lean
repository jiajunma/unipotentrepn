import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Winding numbers for the central matrix and its lifted phase -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.ScalarCircle
open scoped Real ComplexConjugate

theorem winding_unit (n : ℕ) (t : ℝ) :
    conj (Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I))) * Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : conj ((n : ℂ) * ((t : ℂ) * Complex.I)) +
      (n : ℂ) * ((t : ℂ) * Complex.I) = 0 := by
    simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h, Complex.exp_zero]

theorem winding_pi (n : ℕ) :
    Complex.exp ((n : ℂ) * ((π : ℂ) * Complex.I)) = (-1 : ℂ) ^ n := by
  rw [Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

end BMSZ.Theory.Paper.JAMS.ScalarCircle
