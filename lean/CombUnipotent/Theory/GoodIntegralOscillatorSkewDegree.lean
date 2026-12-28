import CombUnipotent.Theory.GoodIntegralOscillatorSkewRows
import CombUnipotent.Theory.GoodIntegralOscillatorSkewLeading

/-! # Row degrees as eigenvalues of the elementary diagonal fields -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem euler (p : Poly ι) (m : ι →₀ ℕ) (i : ι) :
    (pderiv i p * X i).coeff m = p.coeff m * m i := by
  by_cases h : m i = 0
  · rw [coeff_mul_X',ite_eq_right (by simp [Finsupp.mem_support_iff,h]),h,
      Nat.cast_zero,mul_zero]
  obtain ⟨d,rfl⟩ := cut h
  rw [coeff_mul_X,coeff_pderiv,add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one]

def degree (m : (ι × ι) →₀ ℕ) (i : ι) : ℕ := (∑ j, m (i,j)) + ∑ j, m (j,i)

theorem degree_coeff (p : Entries ι) (m : (ι × ι) →₀ ℕ) (i : ι) :
    (field (row i i) p).coeff m = p.coeff m * degree m i := by
  rw [field_row]
  simp [degree,euler,Finset.mul_sum,mul_add]

theorem degree_eq {p : Entries ι} {m : (ι × ι) →₀ ℕ} {i : ι} {c : ℂ}
    (hm : p.coeff m ≠ 0) (h : field (row i i) p = c • p) :
    (degree m i : ℂ) = c := by
  have he := congrArg (fun y : Entries ι ↦ y.coeff m) h
  change (field (row i i) p).coeff m = (c • p).coeff m at he
  rw [degree_coeff,smul_eq_C_mul,coeff_C_mul,mul_comm c] at he
  exact mul_left_cancel₀ hm he

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
