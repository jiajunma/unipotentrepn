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

theorem winding_add (n : ℕ) (s t : ℝ) :
    Complex.exp ((n : ℂ) * ((s + t : ℂ) * Complex.I)) = Complex.exp ((n : ℂ) * ((s : ℂ) * Complex.I)) * Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I)) := by
  rw [← Complex.exp_add]
  simp only [Complex.ofReal_add, add_mul, mul_add]

theorem winding_derivative :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * ((t : ℂ) * Complex.I))) (2 * Complex.I) 0 := by
  simpa using! ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_mul (2 : ℂ)).cexp

theorem norm_from_star (z : ℂ) (hz : z * conj z = 1) :
    ‖z‖ = 1 := by
  have e : ‖z * conj z‖ = ‖(1 : ℂ)‖ := congrArg (fun w : ℂ => ‖w‖) hz
  rw [norm_mul, Complex.norm_conj, norm_one] at e
  apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
  rw [pow_two, e, one_pow]

theorem winding_double (n : ℕ) (t : ℝ) :
    Complex.exp (2 * ((t : ℂ) * Complex.I)) ^ n = Complex.exp ((2 * n : ℂ) * ((t : ℂ) * Complex.I)) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

theorem genuine_contradiction {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (h : ∀ v : V, v = -v) :
    False := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hz : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h v)
  exact smul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hv hz

end BMSZ.Theory.Paper.JAMS.ScalarCircle
