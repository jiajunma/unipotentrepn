import CombUnipotent.Theory.GoodIntegralOscillatorPfAlternant
import CombUnipotent.Theory.GoodIntegralOscillatorPfReplace

/-! # Moving one row in an ordered pair monomial -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

variable {v : Point α → ι} (hv : Function.Injective v)

omit [Fintype α] in
include hv in
theorem at_factor (r : ι) (i j : α) (b : Bool) :
    field (row r (v (i,b))) (factor v j) =
      if j = i then factor (replace r (v (i,b)) ∘ v) j else 0 := by
  have hn := hv.ne (show (j,false) ≠ (j,true) by simp)
  rw [factor,at_pair _ _ _ _ hn]
  cases b <;> simp [hv.eq_iff,factor]

include hv in
theorem at_term (r : ι) (i : α) (b : Bool) :
    field (row r (v (i,b))) (term v) = term (replace r (v (i,b)) ∘ v) := by
  have h₁ : field (row r (v (i,b))) 1 = 0 := by simp [field]
  rw [term,product_rule _ h₁ (field_product _),term,← Finset.mul_prod_erase _ _
    (Finset.mem_univ i)]
  simp only [at_factor hv,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  refine Finset.prod_congr rfl (fun j hj ↦ ?_)
  have hn := (Finset.mem_erase.mp hj).1
  simp [factor,replace,hv.eq_iff,hn]

include hv in
theorem at_alternant (r t : ι) (ht : t ∈ Set.range v) :
    field (row r t) (raw v) = raw (replace r t ∘ v) := by
  rw [raw,raw,field_at_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [field_at_C]
  obtain ⟨x,rfl⟩ := ht
  obtain ⟨⟨i,b⟩,rfl⟩ := σ.surjective x
  exact congrArg (C (eps σ) * ·) (at_term (hv.comp σ.injective) r i b)

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
