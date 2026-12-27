import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import CombUnipotent.Analysis.SymplecticSumForms

/-! # The compact determinant and interchange of the two eigenspaces -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}


namespace OrthogonalSum
open LinearMap

variable (P)

def plus : Module.End ℂ X := (2:ℂ)⁻¹ • (1 + P.S)
def minus : Module.End ℂ X := (2:ℂ)⁻¹ • (1 - P.S)

theorem plus_apply (x : X) : plus P x = (2:ℂ)⁻¹ • (x + P.S x) := rfl
theorem minus_apply (x : X) : minus P x = (2:ℂ)⁻¹ • (x - P.S x) := rfl

theorem plus_add_minus (x : X) : plus P x + minus P x = x := by
  rw [plus_apply,minus_apply]
  module

theorem S_plus (x : X) : P.S (plus P x) = plus P x := by
  rw [plus_apply,map_smul,map_add,P.S_sq,add_comm]

theorem S_minus (x : X) : P.S (minus P x) = -minus P x := by
  rw [minus_apply,map_smul,map_sub,P.S_sq,← neg_sub x,smul_neg]

theorem plus_fixed {x : X} (h : P.S x = x) : plus P x = x := by
  rw [plus_apply,h]
  module

theorem minus_fixed {x : X} (h : P.S x = -x) : minus P x = x := by
  rw [minus_apply,h]
  module

theorem plus_kills {x : X} (h : P.S x = -x) : plus P x = 0 := by
  rw [plus_apply,h,add_neg_cancel,smul_zero]

theorem minus_kills {x : X} (h : P.S x = x) : minus P x = 0 := by
  rw [minus_apply,h,sub_self,smul_zero]

/-- Extension of the positive block by the identity on the negative grade. -/
def positive (g : P.realGroup) : Module.End ℂ X :=
  g.val.toLinearMap.comp (plus P) + minus P

def negative (g : P.realGroup) : Module.End ℂ X :=
  plus P + g.val.toLinearMap.comp (minus P)

theorem pos_apply (g : P.realGroup) (x : X) :
    positive P g x = g.val (plus P x) + minus P x := rfl

theorem neg_apply (g : P.realGroup) (x : X) :
    negative P g x = plus P x + g.val (minus P x) := rfl

theorem S_comm (g : P.realGroup) (hg : g.val ∈ P.compactGroup) (x : X) :
    P.S (g.val x) = g.val (P.S x) :=
  ((P.mem_complexK).mp ⟨hg.1.1,hg.2⟩).2 x

theorem isotropic_plus (hd : P.d = -1) (x y : X) (hx : P.S x = x) (hy : P.S y = y) :
    P.B x y = 0 := by
  have h := P.B_S x y
  rw [hx,hy,hd] at h
  linear_combination (1/2 : ℂ) * h

theorem isotropic_minus (hd : P.d = -1) (x y : X) (hx : P.S x = -x) (hy : P.S y = -y) :
    P.B x y = 0 := by
  have h := P.B_S x y
  rw [hx,hy,hd,map_neg,map_neg,LinearMap.neg_apply,neg_neg] at h
  linear_combination (1/2 : ℂ) * h

theorem complementary (hd : P.d = -1) (g : P.realGroup) (hg : g.val ∈ P.compactGroup) :
    P.B.comp (positive P g) (negative P g) = P.B := by
  ext x y
  have hx : P.S (g.val (plus P x)) = g.val (plus P x) := by
    rw [S_comm _ _ hg,S_plus]
  have hy : P.S (g.val (minus P y)) = -g.val (minus P y) := by
    rw [S_comm _ _ hg,S_minus,map_neg]
  rw [BilinForm.comp_apply,pos_apply,OrthogonalSum.neg_apply,LinearMap.BilinForm.add_left,LinearMap.BilinForm.add_right,LinearMap.BilinForm.add_right,
    isotropic_plus P hd _ _ hx (S_plus P y),isotropic_minus P hd _ _ (S_minus P x) hy,
    hg.1.1]
  conv_rhs =>
    rw [← plus_add_minus P x,← plus_add_minus P y,LinearMap.BilinForm.add_left,LinearMap.BilinForm.add_right,LinearMap.BilinForm.add_right,
      isotropic_plus P hd _ _ (S_plus P x) (S_plus P y),
      isotropic_minus P hd _ _ (S_minus P x) (S_minus P y)]

variable [FiniteDimensional ℂ X]

theorem complementary_det (hd : P.d = -1) (g : P.realGroup) (hg : g.val ∈ P.compactGroup) :
    LinearMap.det (positive P g) * LinearMap.det (negative P g) = 1 := by
  classical
  let b := Module.finBasis ℂ X
  have h := congrArg Matrix.det (BilinForm.toMatrix_comp b b P.B (positive P g) (negative P g))
  rw [complementary P hd g hg,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    det_toMatrix,det_toMatrix] at h
  apply mul_right_cancel₀ ((BilinForm.nondegenerate_iff_det_ne_zero b).mp P.nondegenerate)
  rw [one_mul,mul_right_comm,← h]

theorem opposite_det (hd : P.d = -1) (g : P.realGroup) (hg : g.val ∈ P.compactGroup) :
    LinearMap.det (negative P g) = (LinearMap.det (positive P g))⁻¹ :=
  inv_eq_of_mul_eq_one_right (complementary_det P hd g hg) |>.symm


end OrthogonalSum
end BMSZ.Analysis.Symplectic
