import CombUnipotent.Analysis.SymplecticGeneral
import CombUnipotent.Classical.HoweSwap

/-!
# Reversing a pair on the original two classical spaces

The bilinear adjoint reverses the two factors. The trace form and the
quarter turn both acquire a minus sign, so the Hermitian metric is unchanged.
-/

noncomputable section
namespace BMSZ.ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} (hd : C.IsHoweDual D)

theorem exchange_form (f g : V →ₗ[ℂ] W) :
    D.homB C (C.swapEquiv D hd f) (C.swapEquiv D hd g) = -C.homB D f g := by
  change D.homB C (C.bilAdjoint D f) (C.bilAdjoint D g) = _
  rw [homB_apply,C.bilAdjoint_bilAdjoint D hd,LinearMap.neg_comp,map_neg,
    LinearMap.trace_comp_comm',hd.d_eq,neg_mul,mul_neg,neg_neg,← C.homB_apply,C.homB_swap D hd]

theorem exchange_turn (f : V →ₗ[ℂ] W) :
    C.swapEquiv D hd (C.homL D f) = -D.homL C (C.swapEquiv D hd f) := by
  change C.bilAdjoint D (C.homL D f) = _
  rw [C.bilAdjoint_homL D hd]
  ext y
  change C.L (C.bilAdjoint D f (-D.L y)) = -C.L (C.bilAdjoint D f (D.L y))
  rw [map_neg,map_neg]

theorem exchange_real (f : V →ₗ[ℂ] W) :
    C.swapEquiv D hd (C.homJ D f) = D.homJ C (C.swapEquiv D hd f) :=
  C.bilAdjoint_homJ D f

theorem exchange_metric (f g : V →ₗ[ℂ] W) :
    (D.howeSpace C hd.symm).h (C.swapEquiv D hd f) (C.swapEquiv D hd g) =
      (C.howeSpace D hd).h f g := by
  change D.homB C (D.homL C (C.swapEquiv D hd f)) (D.homJ C (C.swapEquiv D hd g)) =
    C.homB D (C.homL D f) (C.homJ D g)
  have h := exchange_form hd (C.homL D f) (C.homJ D g)
  rw [exchange_turn,exchange_real,LinearMap.BilinForm.neg_left] at h
  exact neg_injective h

open Analysis.Symplectic

theorem exchange_action (g : C.realGroup) (k : D.realGroup) (f : V →ₗ[ℂ] W) :
    C.swapEquiv D hd ((pair hd g k).val f) =
      (pair hd.symm k g).val (C.swapEquiv D hd f) :=
  C.bilAdjoint_howeAction D g.prop.1 k.prop.1 f

end BMSZ.ClassicalSpace
