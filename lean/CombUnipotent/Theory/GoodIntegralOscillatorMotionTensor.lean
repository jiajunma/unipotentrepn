import CombUnipotent.Theory.GoodIntegralOscillatorMotionDerivative

/-! # First variation of simultaneous row and column substitution -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]

open Skew

def tensor (A : ι → ι → ℂ) (u v : ι × ι) := A u.1 v.1 * A u.2 v.2

def delta (H : ι → ι → ℂ) (u v : ι × ι) :=
  H u.1 v.1 * (if u.2 = v.2 then 1 else 0) +
    (if u.1 = v.1 then 1 else 0) * H u.2 v.2

omit [Fintype ι] in
theorem begin_tensor {A : ℝ → ι → ι → ℂ} (h : start A) :
    start (tensor ∘ A) := by
  rintro ⟨u,v⟩ ⟨r,t⟩
  unfold start at h
  simp [tensor,h,ite_and]
  split_ifs <;> rfl

omit [Fintype ι] in
theorem tangent_tensor {A : ℝ → ι → ι → ℂ} {H : ι → ι → ℂ}
    (h : start A) (d : tangent A H) : tangent (tensor ∘ A) (delta H) := by
  intro u v
  have hd := (d u.1 v.1).fun_mul (d u.2 v.2)
  rw [h,h] at hd
  exact hd

theorem delta_basic (r t : ι) : delta (basic r t) = row r t := by
  funext ⟨i,j⟩ ⟨k,l⟩
  simp [delta,basic,row,Finset.sum_apply,ite_and,Finset.sum_ite_irrel,mul_ite]
  rw [eq_comm (a := l) (b := j),eq_comm (a := k) (b := i)]
  congr 1 <;> split_ifs <;> rfl

omit [Fintype ι] in
theorem delta_add (H K : ι → ι → ℂ) : delta (H + K) = delta H + delta K := by
  funext i j
  simp only [delta,Pi.add_apply,add_mul,mul_add]
  ring

omit [Fintype ι] in
theorem delta_smul (c : ℂ) (H : ι → ι → ℂ) : delta (c • H) = c • delta H := by
  funext i j
  simp only [delta,Pi.smul_apply,smul_eq_mul]
  ring

theorem field_smul (c : ℂ) (H : ι → ι → ℂ) (p : Poly ι) :
    field (c • H) p = c • field H p := by
  simp only [field,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
