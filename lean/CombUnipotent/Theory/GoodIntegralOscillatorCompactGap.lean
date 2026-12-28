import CombUnipotent.Theory.GoodIntegralOscillatorCompactRootSum

/-! # The two exact integral walls for the normalized quaternionic parameter -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

variable {i : Fin n} (h : Adjacent x y i)

include h

theorem gap : value y - value x = 4 * (x i - 2 * i.val) - 2 := by
  rw [value_split,value_split,root_sum,root_sum,add_sub_add_comm,← mul_sub,← mul_sub,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ by
    rw [h.same _ hj,sub_self])]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ by
    rw [h.same _ hj,sub_self])]
  rw [h.move]
  ring

theorem up : value y - value x + 2 = 4 * (x i - 2 * i.val) := by rw [gap h]; ring

theorem down : value x - value y + 2 = -4 * (x i - 2 * i.val - 1) := by
  rw [← neg_sub,gap h]
  ring

theorem both :
    value y - value x + 2 ≠ 0 ∧ value x - value y + 2 ≠ 0 ↔
      (x i - 2 * i.val - 1) * (x i - 2 * i.val) ≠ 0 := by
  rw [up h,down h]
  simp [and_comm]

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
