import CombUnipotent.Theory.GoodIntegralOscillatorFischerLemma

/-! # Elementary matrix fields on tensor coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

def basic (i j : ι) (u v : ι) : ℂ := if u = i ∧ v = j then 1 else 0

theorem field_basic (i j : ι) (p : Poly ι) :
    field (basic i j) p = pderiv j p * X i := by
  simp [field,basic,ite_and,ite_smul,Finset.sum_ite_irrel]

theorem field_plus (A B : ι → ι → ℂ) (p : Poly ι) :
    field (A+B) p = field A p + field B p := by
  simp only [field,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem field_sum {α : Type} (s : Finset α) (A : α → ι → ι → ℂ) (p : Poly ι) :
    field (∑ r ∈ s, A r) p = ∑ r ∈ s, field (A r) p := by
  induction s using Finset.induction_on with
  | empty => simp [field]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,field_plus,ih]

omit [Fintype ι] in
theorem opposite_basic (i j : ι) : opposite (basic i j) = basic j i := by
  funext u v
  simp [opposite,basic,and_comm]

omit [Fintype ι] in
theorem opposite_plus (A B : ι → ι → ℂ) :
    opposite (A+B) = opposite A + opposite B := by
  funext u v
  simp [opposite]

omit [Fintype ι] in
theorem opposite_sum {α : Type} (s : Finset α) (A : α → ι → ι → ℂ) :
    opposite (∑ r ∈ s, A r) = ∑ r ∈ s, opposite (A r) := by
  funext u v
  simp [opposite,Finset.sum_apply]

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
