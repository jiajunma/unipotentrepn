import CombUnipotent.Theory.GoodIntegralOscillatorMotionPartial

/-! # Fischer adjoints of simultaneous matrix substitutions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]
open Skew

variable (A : ι → ι → ℂ)

theorem fixed (c : ℂ) (q : Poly ι) :
    pairing (C c) (apply A q) = pairing (C c) q := by
  induction q using MvPolynomial.induction_on with
  | C c' => simp [apply]
  | add p q hp hq => rw [map_add,add_right,hp,hq,add_right]
  | mul_X p j _ =>
    have he : apply A (X j) = coordinate A j := aeval_X _ _
    rw [map_mul,he,coordinate,Finset.mul_sum,sum_right,← Fischer.adjoint,pderiv_C,zero_left]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_smul_comm,smul_right,← Fischer.adjoint,pderiv_C,zero_left,mul_zero]

theorem dual (p q : Poly ι) : pairing (apply A p) q = pairing p (apply (opposite A) q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
    rw [fixed]
    simp [apply]
  | add p r hp hr => rw [map_add,add_left,hp,hr,add_left]
  | mul_X p j hp =>
    have he : apply A (X j) = coordinate A j := aeval_X _ _
    rw [map_mul,he,coordinate,Finset.mul_sum,sum_left,Fischer.transpose p,chain,sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm,smul_left,Fischer.transpose,hp,smul_right,opposite,starRingEnd_self_apply]

theorem transpose_tensor (p q : Entries ι) :
    pairing (apply (tensor A) p) q = pairing p (apply (tensor (opposite A)) q) := by
  have he : opposite (tensor A) = tensor (opposite A) := by
    funext i j
    simp [opposite,tensor]
  rw [dual,he]

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
