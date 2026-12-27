import CombUnipotent.Cartans.RealMatrixInvariants
import CombUnipotent.Cartans.RealMatrixSpectrum

/-! # The centralizer of a separating diagonal family -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open FormData Matrix
variable {I : Type} [DecidableEq I] [Fintype I]
  (D : FormData I) {T : Set (I → ℂ)} (f : Vec I ≃ₗ[ℂ] Vec I)

def centralizes (f : Vec I ≃ₗ[ℂ] Vec I) (T : Set (I → ℂ)) : Prop :=
  ∀ z ∈ T, ∀ x, f (scales z x) = scales z (f x)

omit [DecidableEq I] [Fintype I] in
theorem centralizes_of_scale (T : Set (I → ℂ)) {z : I → ℂ}
    (h : ∀ x, f x = scales z x) : centralizes f T := by
  intro w _ x
  rw [h,h]
  funext i
  exact mul_right_comm _ _ _

theorem diagonal (ht : separates T) (hf : centralizes f T) :
    ∃ z, matrixOf f = Matrix.diagonal z := by
  refine ⟨fun i ↦ matrixOf f i i,?_⟩
  ext i j
  rw [Matrix.diagonal_apply]
  by_cases h : i = j
  · rw [ite_eq_left h,h]
  rw [ite_eq_right h]
  by_contra hn
  obtain ⟨w,hw,he⟩ := ht i j h
  exact he (same_value f (hf w hw) hn)

theorem scale_of_diagonal {z : I → ℂ} (h : matrixOf f = Matrix.diagonal z) (x : Vec I) :
    f x = scales z x := by
  rw [← matrixOf_apply f x,h,diagonal_action]

theorem reciprocal_of_isometry (hf : f ∈ D.space.realGroup) {z : I → ℂ}
    (h : matrixOf f = Matrix.diagonal z) (i : I) : z i * z (D.partner i) = 1 := by
  have he : ∀ x y, D.B (f x) (f y) = D.B x y := hf.1
  have ht := he (letter i) (letter (D.partner i))
  rw [scale_of_diagonal f h,scale_of_diagonal f h,letter_scale,letter_scale,
    LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,B_letter,
    letter_apply,ite_eq_left rfl,mul_one,← mul_assoc] at ht
  exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (D.b_sq i)) (ht.trans (one_mul _).symm)

theorem real_of_isometry (hf : f ∈ D.space.realGroup) {z : I → ℂ}
    (h : matrixOf f = Matrix.diagonal z) (i : I) : z (D.real i) = conj (z i) := by
  have he : ∀ x, D.J (f x) = f (D.J x) := hf.2
  have ht := he (letter i)
  rw [scale_of_diagonal f h,letter_scale,map_smulₛₗ,J_letter,map_smul,
    scale_of_diagonal f h,letter_scale] at ht
  have hh := congrFun ht (D.real i)
  simp only [Pi.smul_apply,smul_eq_mul,letter_apply,ite_true,mul_one] at hh
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (D.j_sq i))
    (hh.symm.trans (mul_comm _ _))

end BMSZ.Counting.RealMatrix.Change
