import CombUnipotent.Theory.GoodIntegralOscillatorTubeFinite

/-! # Finite matrix functions and multivariate polynomial substitutions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Tube
open FineExterior (RightFinite)

variable {K : Type} [Group K] [TopologicalSpace K]

namespace FiniteFunction
variable {ι : Type} {f : K → ℂ}

theorem sum (s : Finset ι) (g : ι → K → ℂ) (hf : ∀ i, FiniteFunction (g i)) :
    FiniteFunction (fun k ↦ ∑ i ∈ s, g i k) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant (K := K) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem prod (s : Finset ι) (g : ι → K → ℂ) (hf : ∀ i, FiniteFunction (g i)) :
    FiniteFunction (fun k ↦ ∏ i ∈ s, g i k) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using constant (K := K) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

open MvPolynomial

theorem polynomial {z : K → ι → ℂ} (hz : ∀ i, FiniteFunction (fun k ↦ z k i))
    (p : MvPolynomial ι ℂ) : FiniteFunction (fun k ↦ eval (z k) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact constant _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul,eval_X]; exact hp.mul (hz j)

variable [Fintype ι] [DecidableEq ι] {M : K → Matrix ι ι ℂ}
  (hm : ∀ i j, FiniteFunction (fun k ↦ M k i j))

include hm

theorem determinant : FiniteFunction (fun k ↦ (M k).det) := by
  simp only [Matrix.det_apply']
  exact sum _ _ fun _ ↦ (constant _).mul (prod _ _ fun _ ↦ hm _ _)

theorem adjugate (i j : ι) : FiniteFunction (fun k ↦ (M k).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply determinant (M := fun k ↦ (M k).updateRow j (Pi.single i 1))
  intro r t
  by_cases h : r = j
  · simp only [Matrix.updateRow_apply,ite_eq_left h]
    exact constant _
  simp only [Matrix.updateRow_apply,ite_eq_right h]
  exact hm _ _

end FiniteFunction
end OscillatorChoice.Rallis.Tube

end BMSZ.Theory.GoodIntegral
