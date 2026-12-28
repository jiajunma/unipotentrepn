import CombUnipotent.Theory.GoodIntegralOscillatorCompactPassage

/-! # Expanding the twisted Casimir across multiplication -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

variable (a : ℤ) (r t : Point (Fin n))

theorem act_product (w v : Poly (Slot (Fin n))) :
    act a r t (w*v) = field (row r t) w * v + w * act a r t v := by
  rw [act,act,field_product]
  split
  · rw [mul_sub,mul_smul_comm,add_sub_assoc]
  rfl

theorem act_sum (w v : Poly (Slot (Fin n))) :
    act a r t (w+v) = act a r t w + act a r t v := by
  simp only [act,sum_fields]
  split
  · rw [smul_add,add_sub_add_comm]
  rfl

theorem twice_product (w v : Poly (Slot (Fin n))) :
    act a r t (act a t r (w*v)) =
      field (row r t) (field (row t r) w) * v +
        (field (row t r) w * act a r t v + field (row r t) w * act a t r v) +
        w * act a r t (act a t r v) := by
  rw [act_product,act_sum,act_product,act_product]
  ring

def raw (w : Poly (Slot (Fin n))) :=
  ∑ r, ∑ t, field (row r t) (field (row t r) w)

def mixed (a : ℤ) (w v : Poly (Slot (Fin n))) :=
  ∑ r, ∑ t, field (row r t) w * act a t r v

theorem expand (w v : Poly (Slot (Fin n))) :
    operator n a (w*v) - w * operator n a v = raw w * v + 2 * mixed a w v := by
  simp only [operator,twice_product,raw,mixed,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum,add_sub_cancel_right]
  rw [Finset.sum_comm (f := fun r t ↦ field (row t r) w * act a r t v)]
  simp only [Finset.sum_add_distrib,two_mul]

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
