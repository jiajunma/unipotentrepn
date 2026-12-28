import CombUnipotent.Theory.GoodIntegralOscillatorCompactArrow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Linear substitutions tested against arbitrary algebraic functionals -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]

def coordinate (A : ι → ι → ℂ) (j : ι) : Poly ι := ∑ i, A i j • X i

def apply (A : ι → ι → ℂ) : Poly ι →ₐ[ℂ] Poly ι := aeval (coordinate A)

theorem variable_field (A : ι → ι → ℂ) (j : ι) :
    field A (X j) = coordinate A j := by
  simp [field,coordinate,pderiv_X,Pi.single_apply,ite_mul,smul_ite]

def start (A : ℝ → ι → ι → ℂ) := ∀ i j, A 0 i j = if i = j then 1 else 0
def tangent (A : ℝ → ι → ι → ℂ) (H : ι → ι → ℂ) :=
  ∀ i j, HasDerivAt (fun t ↦ A t i j) (H i j) 0

variable {A : ℝ → ι → ι → ℂ} {H : ι → ι → ℂ}

theorem identity (h : start A) (p : Poly ι) : apply (A 0) p = p := by
  unfold start at h
  have he : coordinate (A 0) = X := by
    funext j
    simp [coordinate,h,ite_smul]
  rw [apply,he,aeval_X_left]
  rfl

theorem product (f : Poly ι →ₗ[ℂ] ℂ) (A : ι → ι → ℂ) (p : Poly ι) (j : ι) :
    f (p * coordinate A j) = ∑ i, A i j * f (p * X i) := by
  simp only [coordinate,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
