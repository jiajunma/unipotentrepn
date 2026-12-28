import CombUnipotent.Theory.GoodIntegralOscillatorCompactMixed

/-! # The skew quadratic vector field in a noncompact direction -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

variable (u v : Point (Fin n)) (a : ℤ)

def quadratic (u v : Point (Fin n)) (p : Poly (Slot (Fin n))) :=
  ∑ r, ∑ s, entry u r * entry v s * pderiv (r,s) p

def direction (a : ℤ) (i : Fin n) (p : Poly (Slot (Fin n))) :=
  quadratic (i,false) (i,true) p - (a:ℂ) • (edge i * p)

variable (hp : Alternating p)
include hp

theorem skew_row : field (row u v) p = ∑ s, entry u s * pderiv (v,s) p := by
  rw [field_row,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eq_neg_of_add_eq_zero_left (hp s v),entry]
  ring

theorem quadratic_right :
    (∑ r, entry u r * field (row v r) p) = quadratic u v p := by
  simp only [skew_row _ _ hp,Finset.mul_sum,quadratic,mul_assoc]

theorem quadratic_left :
    (∑ r, entry r v * field (row u r) p) = quadratic u v p := by
  simp only [skew_row _ _ hp,Finset.mul_sum,quadratic]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eq_neg_of_add_eq_zero_left (hp s r),entry,entry,entry]
  ring

theorem mixed_skew :
    mixed a (entry u v) p =
      2 * quadratic u v p - (2 * ((a:ℂ) + n)) • (entry u v * p) := by
  rw [mixed_entry,quadratic_left _ _ hp,quadratic_right _ _ hp,← two_mul]

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
