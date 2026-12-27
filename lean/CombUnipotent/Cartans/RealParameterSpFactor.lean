import CombUnipotent.Cartans.RealMatrixSpQuotient
import CombUnipotent.Cartans.SpParameters
import CombUnipotent.Cartans.RealParameterTwist

/-! # The determinant factor for the full symplectic Cartan in the compact model -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

abbrev Axis (t k : ℕ) (A : Type) := Space (Fin t) A k
abbrev Base (t k : ℕ) (A : Type) := Diagonal t k 0 A
abbrev Lie (t k : ℕ) (A : Type) := Tangent t k 0 A

omit [Fintype A] in
theorem component_one : component (1 : Base t k A) = 1 := by
  simpa [RealTorus.exp_zero] using component_form (1 : A → ℤˣ) (0 : Lie t k A)

omit [Fintype A] in
theorem component_exp (v : Lie t k A) : component (exponential v) = 1 := by
  simpa using component_form (1 : A → ℤˣ) v

omit [Fintype A] in
theorem component_sign (x : A → ℤˣ) : component (signs t k 0 x) = x := by
  simpa [RealTorus.exp_zero] using component_form x (0 : Lie t k A)

def factor (t k : ℕ) (A : Type) [Fintype A] : Base t k A →* ℂ where
  toFun z := Cover.determinant A (component z) * ∏ j, eval z (compactAxis j)
  map_one' := by simp [component_one,eval_one]
  map_mul' x y := by rw [component_mul,map_mul]; simp only [eval_mul,prod_mul_distrib]
                     ring

theorem factor_signs (x : A → ℤˣ) :
    factor t k A (signs t k 0 x) = Cover.determinant A x := by
  change Cover.determinant _ _ * (∏ _ : Fin k, (1:ℂ)) = _
  rw [component_sign,prod_const_one,mul_one]

theorem factor_exp (v : Lie t k A) :
    factor t k A (exponential v) = Complex.exp (∑ j, v.val (compactAxis j)) := by
  change Cover.determinant _ _ * (∏ j, eval (exponential v) (compactAxis j)) = _
  rw [component_exp,map_one,one_mul,Complex.exp_sum]
  rfl

theorem factor_ne (z : Base t k A) : factor t k A z ≠ 0 := by
  rw [← decomposition z,map_mul,factor_signs,factor_exp]
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  intro h
  have he := map_mul (Cover.determinant A) (component z) (component z)⁻¹
  rw [mul_inv_cancel,map_one,h,zero_mul] at he
  exact one_ne_zero he

end BMSZ.Counting.CartanSp.Meta
