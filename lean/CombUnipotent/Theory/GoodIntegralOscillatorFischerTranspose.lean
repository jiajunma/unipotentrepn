import CombUnipotent.Theory.GoodIntegralOscillatorFischerNorm

/-! # Polynomial multiplication and differentiation are Fischer adjoints -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]

variable (p q : MvPolynomial ι ℂ)

theorem basis (d : ι →₀ ℕ) (c : ℂ) :
    pairing p (monomial d c) = p.coeff d * conj c * weight d := by
  rw [on_superset p _ support_monomial_subset]
  simp [coeff_monomial]

theorem adjoint (i : ι) : pairing (pderiv i p) q = pairing p (q * X i) := by
  induction q using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [basis,X,monomial_mul_monomial,basis,coeff_pderiv,weight_next,mul_one,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  | add v w hv hw => rw [add_right,add_mul,add_right,hv,hw]

theorem transpose (i : ι) : pairing (p * X i) q = pairing p (pderiv i q) := by
  rw [← star,← adjoint,star]

theorem ext {p q : MvPolynomial ι ℂ} (h : ∀ w, pairing p w = pairing q w) : p = q := by
  apply MvPolynomial.ext
  intro d
  have he := h (monomial d 1)
  rw [basis,basis] at he
  exact mul_right_cancel₀ (by simp : conj (1 : ℂ) ≠ 0)
    (mul_right_cancel₀ (Nat.cast_ne_zero.mpr (weight_pos d).ne') he)

end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
