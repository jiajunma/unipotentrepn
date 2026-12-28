import CombUnipotent.Theory.GoodIntegralOscillatorPfVariation

/-! # The alternant depends only on the skew differences -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

omit [Fintype ι] in
theorem alternating (v : Point α → ι) : Alternating (raw v) := by
  intro r t
  rw [variation,variation,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  let p : Perm (Point α) := swap (i,false) (i,true)
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add,← add_mul]
  refine cancel _ (Equiv.mulRight p) (fun σ ↦ ?_) (fun σ ↦ ?_)
  · change eps (σ * p) = _
    simp [eps,p,map_mul,sign_swap (show (i,false) ≠ (i,true) by simp)]
  change (pderiv (r,t) (factor (v ∘ (σ*p)) i) + pderiv (t,r) (factor (v ∘ (σ*p)) i)) *
    (∏ j ∈ Finset.univ.erase i, factor (v ∘ (σ*p)) j) = _
  congr 1
  · have hl : p (i,false) = (i,true) := swap_apply_left _ _
    have hr : p (i,true) = (i,false) := swap_apply_right _ _
    simp only [factor,Function.comp_apply,Perm.mul_apply,hl,hr]
    exact antisymmetric _ _ _ _
  apply Finset.prod_congr rfl
  intro j hj
  have hn := (Finset.mem_erase.mp hj).1
  have he (b : Bool) : p (j,b) = (j,b) :=
    swap_apply_of_ne_of_ne (by simp [hn]) (by simp [hn])
  simp only [factor,Function.comp_apply,Perm.mul_apply,he]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
