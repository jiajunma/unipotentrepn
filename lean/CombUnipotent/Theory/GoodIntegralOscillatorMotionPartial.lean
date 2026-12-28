import CombUnipotent.Theory.GoodIntegralOscillatorMotionEvaluate

/-! # The polynomial chain rule and skew substitution -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]
open Skew

variable (A : ι → ι → ℂ)

theorem partial_coordinate (i j : ι) : pderiv i (coordinate A j) = C (A i j) := by
  simp [coordinate,smul_eq_C_mul,pderiv_X,Pi.single_apply,mul_ite]

theorem chain (i : ι) (p : Poly ι) :
    pderiv i (apply A p) = ∑ j, A i j • apply A (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [apply]
  | add p q hp hq => simp only [map_add,hp,hq,smul_add,Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul,pderiv_mul,hp,Finset.sum_mul]
    have he : apply A (X j) = coordinate A j := aeval_X _ _
    simp only [pderiv_mul,map_add,map_mul,smul_add,Finset.sum_add_distrib,smul_mul_assoc,he,
      partial_coordinate]
    simp [pderiv_X,Pi.single_apply,apply,smul_eq_C_mul,ite_mul,smul_ite,mul_comm]

theorem skew {p : Entries ι} (hp : Alternating p) : Alternating (apply (tensor A) p) := by
  intro r t
  rw [chain,chain,Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [tensor,mul_comm (A t j),← smul_add,← map_add,hp i j,map_zero,smul_zero]

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
