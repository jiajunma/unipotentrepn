import CombUnipotent.Cartans.RealMatrixSpIsometry

/-! # Coordinates of a normalized adapted frame preserve the classical space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Regular
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W} {D : Data I}

namespace Frame
variable [Fintype I] [DecidableEq I] (F : Frame C D)

abbrev coords : V ≃ₗ[ℂ] Vec I := F.b.equivFun

theorem coords_self (i : I) : F.coords (F.b i) = letter i := by
  funext j
  simp only [coords,letter_apply,F.b.equivFun_self,eq_comm]

theorem coords_J (x : V) : F.coords (C.J x) = D.J (F.coords x) := by
  rw [← F.b.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smulₛₗ C.J,map_smul,F.J,map_smul,map_smul,map_smulₛₗ D.J,
    F.coords_self,F.coords_self,D.J_letter]

theorem coords_K (x : V) : F.coords (Regular.K C x) = Regular.K D.space (F.coords x) := by
  rw [D.K_eq,← F.b.sum_repr x,map_sum,map_sum]
  rw [show Regular.K C (∑ i, F.b.repr x i • F.b i) = ∑ i, conj (F.b.repr x i) • Regular.K C (F.b i) by
    simp only [Regular.K,map_sum,map_smul,map_smulₛₗ],map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,F.K,map_smul,map_smul,map_smulₛₗ D.K,
    F.coords_self,F.coords_self,D.K_letter]

theorem h_weight (i : I) (y : V) :
    C.h (F.b i) y = conj (F.coords y i) := by
  have h := congrArg (fun z ↦ C.h (F.b i) z) (F.b.sum_repr y)
  simp only [ClassicalSpace.h] at h ⊢
  rw [← h,map_sum,map_sum,sum_eq_single i]
  · rw [map_smulₛₗ C.J,LinearMap.BilinForm.smul_right]
    change conj (F.coords y i) * C.h (F.b i) (F.b i) = _
    rw [F.h,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [map_smulₛₗ C.J,LinearMap.BilinForm.smul_right]
    change _ * C.h (F.b i) (F.b j) = _
    rw [F.h,ite_eq_right hj.symm,mul_zero]
  · simp

theorem coords_h (x y : V) :
    D.space.h (F.coords x) (F.coords y) = C.h x y := by
  change D.B (D.L (F.coords x)) (D.J (F.coords y)) = _
  rw [D.hermitian]
  have h := congrArg (fun z ↦ C.h z y) (F.b.sum_repr x)
  simp only [ClassicalSpace.h] at h ⊢
  rw [← h,map_sum,map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [map_smul C.L,LinearMap.BilinForm.smul_left,← F.h_weight]
  rfl


def iso : Isometry C D.space :=
  ⟨F.coords,carries_B F.hd F.coords F.coords_K F.coords_h,F.coords_J,F.coords_h⟩

include F in
theorem signature [FiniteDimensional ℂ V] :
    C.gradingSignature = D.space.gradingSignature :=
  (isometry_iff (C := C) (E := D.space) F.he F.hd).mp ⟨F.iso⟩

end Frame

end BMSZ.Counting.RealMatrix.Standard
