import CombUnipotent.Theory.GoodIntegralOscillatorSkewPrincipal
import Mathlib.GroupTheory.Perm.Sign

/-! # Differentiating finite products of matrix coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

omit [Fintype ι] [Fintype α] in
theorem product_rule (D : Poly ι → Poly ι)
    (h₁ : D 1 = 0) (h : ∀ p q, D (p*q) = D p * q + p * D q)
    (s : Finset α) (f : α → Poly ι) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp [h₁]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,h,ih,Finset.sum_insert ha,Finset.erase_insert ha,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have he : i ≠ a := fun e ↦ ha (e ▸ hi)
    rw [Finset.erase_insert_of_ne he.symm,Finset.prod_insert
      (fun ht ↦ ha (Finset.mem_of_mem_erase ht)),mul_left_comm]

omit [Fintype α] in
theorem field_at_sum (A : ι → ι → ℂ) (s : Finset α) (f : α → Poly ι) :
    field A (∑ i ∈ s, f i) = ∑ i ∈ s, field A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [field]
  | insert a s ha ih =>
    have h (p q : Poly ι) : field A (p+q) = field A p + field A q := by
      simp only [field,map_add,add_mul,smul_add,Finset.sum_add_distrib]
    rw [Finset.sum_insert ha,Finset.sum_insert ha,h,ih]

theorem field_at_C (A : ι → ι → ℂ) (c : ℂ) (p : Poly ι) :
    field A (C c * p) = C c * field A p := by
  rw [field_product]
  have h : field A (C c) = 0 := by simp [field]
  rw [h,zero_mul,zero_add]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
