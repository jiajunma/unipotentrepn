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

theorem winding_square (n : ℕ) (t : ℝ) :
    Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I)) ^ 2 = Complex.exp (2 * ((t : ℂ) * Complex.I)) ^ n := by
  conv =>
    rhs
    rw [← Complex.exp_natCast_mul]
  rw [pow_two, ← Complex.exp_add]
  exact congrArg Complex.exp (by ring)

theorem winding_surjective (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ t : ℝ, Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I)) = z := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have h' := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h'
    simpa using h'
  refine ⟨z.arg / (n : ℝ), ?_⟩
  rw [show (n : ℂ) * (((z.arg / (n : ℝ) : ℝ) : ℂ) * Complex.I) = (z.arg : ℂ) * Complex.I by
    push_cast
    field_simp [hnC] <;> ring]
  exact h

theorem odd_winding (n : ℕ) (hn : n % 2 = 1) :
    (-1 : ℂ) ^ n = -1 := by
  have h : Odd n := ⟨n / 2, by omega⟩
  exact h.neg_one_pow

end BMSZ.Theory.Paper.JAMS.ScalarCircle
