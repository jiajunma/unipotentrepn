import CombUnipotent.Theory.SiegelEigenlineDual

/-! # Exponentiation on an eigenspace -/

noncomputable section

namespace BMSZ.Theory.SiegelGeneration
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation
open SiegelEigenline NormedSpace

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

theorem exp_mul (h : X * P = z • P) : exp X * P = Complex.exp z • P := by
  let u : ℂ → Mat m := fun t ↦ Complex.exp ((1-t)*z) • (exp (t • X) * P)
  have hg (t : ℂ) : HasDerivAt u 0 t := by
    have hs := (((hasDerivAt_id' t).const_sub 1).mul_const z).cexp
    have ht := (hasDerivAt_exp_smul_const X t).mul_const P
    rw [mul_assoc,h,mul_smul_comm] at ht
    have he := hs.smul ht
    simp only [neg_one_mul,mul_neg,smul_smul,neg_smul,add_neg_cancel] at he
    exact he
  have he := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) 1 0
  simpa only [u,sub_self,zero_mul,Complex.exp_zero,one_smul,sub_zero,one_mul,zero_smul,
    exp_zero] using he

theorem imaginary (hz : star z * z = 1) : star (Complex.log z) = - Complex.log z := by
  have hn := congrArg norm hz
  rw [_root_.norm_mul,norm_star,norm_one] at hn
  have h : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  apply Complex.ext <;> simp [Complex.log_re,h]

end BMSZ.Theory.SiegelGeneration
