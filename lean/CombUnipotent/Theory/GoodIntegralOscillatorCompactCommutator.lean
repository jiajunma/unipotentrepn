import CombUnipotent.Theory.GoodIntegralOscillatorCompactBoth

/-! # Opposite matrix units on the two-form polynomial algebra -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {ι : Type} [Fintype ι]

theorem sum_fields (A : ι → ι → ℂ) (p q : Poly ι) :
    field A (p+q) = field A p + field A q := by
  simp only [field,map_add,add_mul,smul_add,Finset.sum_add_distrib]

theorem field_zero (A : ι → ι → ℂ) : field A 0 = 0 := by simp [field]

theorem compose_entry (r t a b : ι) :
    field (row r t) (field (row t r) (X (a,b) : Entries ι)) =
      field (row r r) (X (a,b) : Entries ι) +
      ((if a = r ∧ b = t then X (t,r) else 0) +
        (if b = r ∧ a = t then X (r,t) else 0)) := by
  rw [at_variable,sum_fields,apply_ite (field _),apply_ite (field _)]
  simp only [at_variable,ite_true,field_zero,ite_and]
  by_cases ha : a = r <;> by_cases hb : b = r <;>
    simp only [ha,hb,ite_true,ite_false] <;> ring

theorem bracket_entry (r t a b : ι) :
    field (row r t) (field (row t r) (X (a,b) : Entries ι)) -
      field (row t r) (field (row r t) (X (a,b))) =
      field (row r r) (X (a,b)) - field (row t t) (X (a,b)) := by
  rw [compose_entry,compose_entry]
  have h : (a = r ∧ b = t) ↔ (b = t ∧ a = r) := and_comm
  have h' : (b = r ∧ a = t) ↔ (a = t ∧ b = r) := and_comm
  simp only [h,h']
  ring

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
