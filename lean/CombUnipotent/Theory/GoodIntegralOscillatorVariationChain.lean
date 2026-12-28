import CombUnipotent.Theory.GoodIntegralOscillatorTubeCongruence

/-! # First derivatives of polynomial functions on moving matrices -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Variation
variable {ι : Type} [Fintype ι]

def rate (z y : ι → ℂ) (p : Poly ι) := ∑ j, y j * eval z (pderiv j p)

theorem rate_product (z y : ι → ℂ) (p q : Poly ι) :
    rate z y (p*q) = rate z y p * eval z q + eval z p * rate z y q := by
  simp only [rate,pderiv_mul,map_add,map_mul,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem chain {Z : ℝ → ι → ℂ} {z y : ι → ℂ} (h₀ : Z 0 = z)
    (h : ∀ i, HasDerivAt (fun t ↦ Z t i) (y i) 0) (p : Poly ι) :
    HasDerivAt (fun t ↦ eval (Z t) p) (rate z y p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [rate] using hasDerivAt_const (𝕜 := ℝ) 0 c
  | add p q hp hq =>
    simpa only [map_add,rate,mul_add,Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p j hp =>
    have hj : rate z y (X j) = y j := by
      simp [rate,pderiv_X,Pi.single_apply,apply_ite (eval z)]
    simp only [map_mul,rate_product,eval_X,hj]
    simpa only [h₀] using hp.fun_mul (h j)

theorem rate_combine (z y w : ι → ℂ) (c : ℂ) (p : Poly ι) :
    rate z y p + c * rate z w p = rate z (fun i ↦ y i + c * w i) p := by
  simp only [rate,Finset.mul_sum,← Finset.sum_add_distrib,add_mul,mul_assoc]

end Variation
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
