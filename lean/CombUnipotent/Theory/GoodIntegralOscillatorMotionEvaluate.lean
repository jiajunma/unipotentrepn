import CombUnipotent.Theory.GoodIntegralOscillatorMotionRows

/-! # Compact changes of coordinates on polynomial functions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]

def substitute (A : ι → ι → ℂ) (z : ι → ℂ) (j : ι) := ∑ i, A i j * z i

theorem evaluation (A : ι → ι → ℂ) (z : ι → ℂ) (p : Poly ι) :
    eval z (apply A p) = eval (substitute A z) p := by
  have he (j : ι) : eval z (coordinate A j) = substitute A z j := by
    simp only [coordinate,map_sum,smul_eq_C_mul,map_mul,eval_C,eval_X,substitute]
  induction p using MvPolynomial.induction_on with
  | C c => simp [apply]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X]
    exact congrArg (_ * ·) ((congrArg (eval z) (aeval_X _ _)).trans (he j))

def bar (A : ι → ι → ℂ) (i j : ι) := conj (A i j)

omit [Fintype ι] in
theorem opposite_bar {A : ι → ι → ℂ} (h : opposite A = -A) :
    opposite (bar A) = -bar A := by
  funext i j
  have he := congrArg conj (congrFun (congrFun h i) j)
  exact he.trans (map_neg _ _)

theorem substitute_bar (A : ι → ι → ℂ) (z : ι × ι → ℂ) (j : ι × ι) :
    conj (substitute (tensor A) z j) =
      substitute (tensor (bar A)) (fun i ↦ conj (z i)) j := by
  simp only [substitute,tensor,bar,map_sum,map_mul]

theorem halves (A : ι → ι → ℂ) (z : ι → ℂ) (j : ι) :
    substitute A (fun i ↦ z i / 2) j = substitute A z j / 2 := by
  simp only [substitute,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
