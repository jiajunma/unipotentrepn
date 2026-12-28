import CombUnipotent.Theory.GoodIntegralOscillatorFischerSymbol

/-! # Linear vector fields and their Hermitian adjoints -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]

def field (A : ι → ι → ℂ) (p : Poly ι) : Poly ι :=
  ∑ i, ∑ j, A i j • (pderiv j p * X i)

def opposite (A : ι → ι → ℂ) (i j : ι) := conj (A j i)

theorem field_product (A : ι → ι → ℂ) (p q : Poly ι) :
    field A (p*q) = field A p * q + p * field A q := by
  simp only [field,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_mul,add_mul,smul_add,smul_mul_assoc,mul_smul_comm,mul_right_comm _ q,
    mul_assoc p]

theorem sum_left {α : Type} (f : α → Poly ι) (q : Poly ι) (s : Finset α) :
    pairing (∑ a ∈ s, f a) q = ∑ a ∈ s, pairing (f a) q := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,add_left,ih]

theorem sum_right {α : Type} (p : Poly ι) (f : α → Poly ι) (s : Finset α) :
    pairing p (∑ a ∈ s, f a) = ∑ a ∈ s, pairing p (f a) := by
  rw [← star,sum_left,map_sum]
  simp_rw [star]

theorem field_transpose (A : ι → ι → ℂ) (p q : Poly ι) :
    pairing (field A p) q = pairing p (field (opposite A) q) := by
  simp only [field,opposite,sum_left,sum_right,smul_left,smul_right,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose,adjoint]

end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
