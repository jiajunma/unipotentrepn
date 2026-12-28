import CombUnipotent.Theory.GoodIntegralOscillatorCompactCasimir
import Mathlib.Order.Interval.Finset.Fin

/-! # Counting the positive root contributions in the paired unitary weights -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def roots (x : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then x i - x j else 0

theorem root_sum (x : Fin n → ℤ) :
    roots x = ∑ i, ((n:ℤ) - 1 - 2 * i.val) * x i := by
  have he (i j : Fin n) : (if i < j then x i - x j else 0) =
      (if i < j then x i else 0) - (if i < j then x j else 0) := by split <;> simp
  simp only [roots,he,Finset.sum_sub_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlo : Finset.univ.filter (fun j ↦ j < i) = Finset.Iio i := by ext; simp
  have hhi : Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i := by ext; simp
  have hi : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
  have hn : 1 ≤ n := Nat.zero_lt_of_lt i.isLt
  rw [← Finset.sum_filter,← Finset.sum_filter,hhi,hlo,Finset.sum_const,Finset.sum_const,
    Fin.card_Ioi,Fin.card_Iio,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub hi,
    Nat.cast_sub hn,Nat.cast_one]
  ring

theorem contributions (x : Fin n → ℤ) (r t : Point (Fin n)) :
    part x r t = (if r = t then (x r.1 - n) ^ 2 else 0) +
      (if r.1 < t.1 then x r.1 - x t.1 else 0) := by
  by_cases he : r = t <;> simp [he,part]

theorem value_split (x : Fin n → ℤ) :
    value x = 2 * (∑ i, (x i - n) ^ 2) + 4 * roots x := by
  simp only [value,contributions,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib,roots]
  ring

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
