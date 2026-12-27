import CombUnipotent.Cartans.RealMatrixSpCartan

/-! # What a real transformation between two charts does on the weight lines -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

variable {J : Type} {D : Data I} {D' : Data J} {f : Vec I ≃ₗ[ℂ] Vec J}
  {e : I ≃ J} {c : I → ℂ} [Fintype I] [Fintype J]

structure RealMap (D : Data I) (D' : Data J) (f : Vec I ≃ₗ[ℂ] Vec J) : Prop where
  hd : D.d = D'.d
  bilinear : ∀ x y, D'.B (f x) (f y) = D.B x y
  real : ∀ x, f (D.J x) = D'.J (f x)

namespace RealMap
variable [DecidableEq I] [DecidableEq J] (h : RealMap D D' f) (l : lineMap f e c)
include h l

theorem bar (i : I) : e (D.bar i) = D'.bar (e i) := by
  by_contra hn
  have hi := h.real (letter i)
  rw [D.J_letter,map_smul,(l _).2,(l i).2,map_smulₛₗ,D'.J_letter] at hi
  have hc := congrFun hi (e (D.bar i))
  simp only [Pi.smul_apply,smul_eq_mul,letter_apply,ite_true,ite_eq_right hn,
    mul_one,mul_zero] at hc
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (D.j_unit _)) (l _).1 hc

theorem pair (i : I) : e (D.pair i) = D'.pair (e i) := by
  by_contra hn
  have hi := h.bilinear (letter i) (letter (D.pair i))
  rw [(l _).2,(l _).2,LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right,D.B_letter,D'.B_letter] at hi
  simp only [letter_apply,ite_true,ite_eq_right (Ne.symm hn),mul_zero,mul_one] at hi
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one D.d_sq)
    (left_ne_zero_of_mul_eq_one (D.k_sq i)) hi.symm

theorem bar_scalar (i : I) :
    D.j i * c (D.bar i) = conj (c i) * D'.j (e i) := by
  have hi := h.real (letter i)
  rw [D.J_letter,map_smul,(l _).2,(l i).2,map_smulₛₗ,D'.J_letter,h.bar l,
    smul_smul,smul_smul] at hi
  exact smul_left_injective ℂ (letter_ne _) hi

theorem pair_scalar (i : I) :
    c i * c (D.pair i) * D'.k (e i) = D.k i := by
  have hi := h.bilinear (letter i) (letter (D.pair i))
  rw [(l _).2,(l _).2,LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right,D.B_letter,D'.B_letter,h.pair l,
    letter_apply,letter_apply,ite_eq_left rfl,ite_eq_left rfl,mul_one,mul_one,h.hd] at hi
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one D'.d_sq)
  rw [← hi]
  ring

theorem compact_scalar (i : I) (hi : D.bar i = D.pair i) :
    D.j i * D.k i = c i * conj (c i) * (D'.j (e i) * D'.k (e i)) := by
  rw [← h.pair_scalar l,← hi]
  calc
    _ = c i * (D.j i * c (D.bar i)) * D'.k (e i) := by ring
    _ = _ := by rw [h.bar_scalar l]; ring
end RealMap

end BMSZ.Counting.RealMatrix.Standard
