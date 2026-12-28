import CombUnipotent.Theory.GoodIntegralOscillatorCompactLeibniz

/-! # The quadratic operator on skew coordinate functions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

variable (r t u v : Point (Fin n))

theorem diff (A : Slot (Fin n) → Slot (Fin n) → ℂ) (w z : Poly (Slot (Fin n))) :
    field A (w - z) = field A w - field A z := by
  simpa only [one_smul] using combine z w 1 A

theorem raw_variable : raw (n := n) (X (u,v)) =
    (4 * n : Poly (Slot (Fin n))) * X (u,v) + 2 * X (v,u) := by
  simp only [raw,compose_entry]
  simp only [at_variable,ite_and,Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel,nsmul_eq_mul,Point]
  ring

theorem raw_entry : raw (entry u v) = (4 * n - 2) * entry u v := by
  have h : raw (entry u v) = raw (n := n) (X (u,v)) - raw (n := n) (X (v,u)) := by
    simp only [entry,raw,diff,Finset.sum_sub_distrib]
  rw [h,raw_variable,raw_variable,entry]
  ring

theorem variation_entry :
    field (row r t) (entry u v) =
      (if t = u then entry r v else 0) + (if t = v then entry u r else 0) := by
  rw [entry,diff,at_variable,at_variable,entry,entry]
  rw [eq_comm (a := u) (b := t),eq_comm (a := v) (b := t)]
  split_ifs <;> ring

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
