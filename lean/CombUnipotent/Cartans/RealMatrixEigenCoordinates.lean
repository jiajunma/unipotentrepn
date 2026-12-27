import CombUnipotent.Cartans.RealMatrixEigenForm

/-! # The normalized matrix form of B, J and the positive Hermitian metric -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

open FormData
variable (he : C.ε = 1) (hd : C.d = 1)

abbrev coords : V ≃ₗ[ℂ] Vec R.Weight := R.weights.equivFun

theorem coords_self (i k : R.Weight) :
    R.coords (R.weights i) k = if i = k then 1 else 0 := R.weights.equivFun_self i k

theorem B_weight (i : R.Weight) (y : V) :
    C.B (R.weights i) y = R.coeff i * R.coords y (R.partner i) := by
  have h := congrArg (C.B (R.weights i)) (R.weights.sum_repr y)
  rw [← h,map_sum,sum_eq_single (R.partner i)]
  · rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  · intro j _ hj
    rw [map_smul,R.weights_B,ite_eq_right hj.symm,smul_zero]
  · simp

theorem coords_B (x y : V) :
    (R.data he hd).B (R.coords x) (R.coords y) = C.B x y := by
  have h := congrArg C.B (R.weights.sum_repr x)
  rw [← h,map_sum,LinearMap.sum_apply,B_apply]
  apply sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,R.B_weight]
  change R.coeff i * R.coords x i * R.coords y (R.partner i) =
    R.coords x i * (R.coeff i * _)
  ring

theorem coords_J (x : V) : R.coords (C.J x) = (R.data he hd).J (R.coords x) := by
  rw [← R.weights.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  have h : C.ε*C.d = 1 := by rw [he,hd,one_mul]
  rw [map_smulₛₗ C.J,map_smul,R.J_weights h,map_smul,map_smulₛₗ (R.data he hd).J]
  congr 1
  funext j
  rw [J_apply,R.coords_self]
  change _ = 1 * conj (R.coords (R.weights i) (R.bar j))
  rw [R.coords_self,one_mul]
  have hh : R.bar i = j ↔ i = R.bar j :=
    ⟨fun hj ↦ by rw [← hj,R.bar_sq],fun hj ↦ by rw [hj,R.bar_sq]⟩
  simp only [hh]
  split <;> simp

theorem h_weight (i : R.Weight) (y : V) :
    C.h (R.weights i) y = conj (R.coords y i) := by
  have h := congrArg (fun z ↦ C.h (R.weights i) z) (R.weights.sum_repr y)
  simp only [ClassicalSpace.h] at h ⊢
  rw [← h,map_sum,map_sum,sum_eq_single i]
  · rw [map_smulₛₗ C.J,LinearMap.BilinForm.smul_right]
    change conj (R.coords y i) * C.h (R.weights i) (R.weights i) = _
    rw [R.weights_h,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [map_smulₛₗ C.J,LinearMap.BilinForm.smul_right]
    change _ * C.h (R.weights i) (R.weights j) = _
    rw [R.weights_h,ite_eq_right hj.symm,mul_zero]
  · simp

theorem coords_h (x y : V) :
    (R.data he hd).space.h (R.coords x) (R.coords y) = C.h x y := by
  change (R.data he hd).B ((R.data he hd).L (R.coords x)) ((R.data he hd).J (R.coords y)) = _
  rw [hermitian]
  have h := congrArg (fun z ↦ C.h z y) (R.weights.sum_repr x)
  simp only [ClassicalSpace.h] at h ⊢
  rw [← h,map_sum,map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [map_smul C.L,LinearMap.BilinForm.smul_left,← R.h_weight]
  rfl

theorem signature : C.gradingSignature = (R.data he hd).space.gradingSignature := by
  apply ClassicalSpace.gradingSignature_eq_of_isometry _ _ R.coords
  intro x
  change ClassicalSpace.phase 1 * (R.data he hd).B (R.coords x) ((R.data he hd).J (R.coords x)) =
    ClassicalSpace.phase C.d * C.B x (C.J x)
  rw [← R.coords_J,R.coords_B,hd]

end Element

end BMSZ.Counting.RealMatrix.Regular
