import CombUnipotent.Theory.GoodIntegralOscillatorCompactCommutator

/-! # The matrix commutator on every polynomial -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {ι : Type} [Fintype ι]

theorem bracket (r t : ι) (p : Entries ι) :
    field (row r t) (field (row t r) p) - field (row t r) (field (row r t) p) =
      field (row r r) p - field (row t t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [field]
  | add p q hp hq =>
    simp only [sum_fields]
    rw [add_sub_add_comm,hp,hq,sub_add_sub_comm]
  | mul_X p i hp =>
    obtain ⟨a,b⟩ := i
    let z : Entries ι := X (a,b)
    have h := bracket_entry r t a b
    simp only [field_product,sum_fields]
    calc
      _ = (field (row r t) (field (row t r) p) -
          field (row t r) (field (row r t) p)) * z +
        p * (field (row r t) (field (row t r) z) -
          field (row t r) (field (row r t) z)) := by dsimp only [z]; ring
      _ = _ := by rw [hp]; dsimp only [z]; rw [h]; ring

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
