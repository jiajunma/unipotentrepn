import CombUnipotent.Theory.SiegelSymCasimirGap

/-! # Expanding the Casimir on products -/

noncomputable section

namespace BMSZ.Theory.SiegelSymCasimir
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)
open SiegelCongruence
open Skew.Compact.Casimir (sum_fields field_zero bracket roots root_sum)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

variable (r t : Fin n)

theorem twice_product (w v : Poly (Slot (Fin n))) :
    field (row r t) (field (row t r) (w*v)) =
      field (row r t) (field (row t r) w) * v +
        (field (row t r) w * field (row r t) v + field (row r t) w * field (row t r) v) +
        w * field (row r t) (field (row t r) v) := by
  rw [field_product,sum_fields,field_product,field_product]
  ring

def mixed (w v : Poly (Slot (Fin n))) :=
  ∑ r, ∑ t, field (row r t) w * field (row t r) v

theorem expand (w v : Poly (Slot (Fin n))) :
    raw (w*v) - w * raw v = raw w * v + 2 * mixed w v := by
  simp only [twice_product,raw,mixed,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum,add_sub_cancel_right]
  rw [Finset.sum_comm (f := fun r t ↦ field (row t r) w * field (row r t) v)]
  simp only [Finset.sum_add_distrib,two_mul]

end BMSZ.Theory.SiegelSymCasimir
