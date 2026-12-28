import CombUnipotent.Theory.GoodIntegralOscillatorSkewJoint
import CombUnipotent.Theory.GoodIntegralOscillatorSkewExclusion

/-! # One principal edge in each row isolates the leading term -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

abbrev Point (ι : Type) := ι × Bool
abbrev Slot (ι : Type) := Point ι × Point ι
abbrev Exponents (ι : Type) := Slot ι →₀ ℕ

def Pivot (x : Slot ι) := x.1.1 = x.2.1 ∧ x.1.2 = false ∧ x.2.2 = true

abbrev diagonal (i : ι) : Slot ι := ((i,false),(i,true))

variable {p : Poly (Slot ι)} {m d : Exponents ι} {i : ι} (hm : Lead Pivot p m)
  (hd : score Pivot m < score Pivot d)

include hm hd in
theorem left_pivot (t : Point ι) :
    (field (row (i,false) t) p).coeff d = (pderiv (t,(i,true)) p * X (diagonal i)).coeff d := by
  rw [field_row]
  simp only [AddMonoidAlgebra.coeff_add,add_apply,coeff_sum]
  have e (j : Point ι) : ¬ Pivot (j,(i,false)) := by simp [Pivot]
  simp_rw [fun j ↦ exclusion hm hd (e j) (j,t),Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single_of_mem (i,true) (Finset.mem_univ _) (fun j _ hj ↦ ?_)]
  exact exclusion hm hd (by
    intro h
    exact hj (Prod.ext h.1.symm h.2.2)) _

include hm hd in
theorem right_pivot (t : Point ι) :
    (field (row (i,true) t) p).coeff d = (pderiv ((i,false),t) p * X (diagonal i)).coeff d := by
  rw [field_row]
  simp only [AddMonoidAlgebra.coeff_add,add_apply,coeff_sum]
  have e (j : Point ι) : ¬ Pivot ((i,true),j) := by simp [Pivot]
  simp_rw [fun j ↦ exclusion hm hd (e j) (t,j),Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single_of_mem (i,false) (Finset.mem_univ _) (fun j _ hj ↦ ?_)]
  exact exclusion hm hd (by
    intro h
    exact hj (Prod.ext h.1 h.2.1)) _

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
