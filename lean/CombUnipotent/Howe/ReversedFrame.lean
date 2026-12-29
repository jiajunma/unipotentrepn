import CombUnipotent.Howe.ReversedForm
import CombUnipotent.Analysis.IntegralFockReflectionPhase

/-!
# An adapted frame after interchanging the two groups

In complexified real coordinates precompose the original frame with
momentum reflection. Its sign cancels the sign from bilinear adjunction.
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open ClassicalSpace Heisenberg SignedIsometry
open scoped InnerProductSpace

variable {l : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  {hd : C.IsHoweDual D}

theorem momentum_twice (x : Phase l) : SignedIsometry.flip l (SignedIsometry.flip l x) = x := by
  ext ⟨i,b⟩
  cases b <;> simp [SignedIsometry.flip]

def momentum (l : ℕ) : Phase l ≃ₗᵢ[ℝ] Phase l :=
  { toLinearEquiv := { __ := SignedIsometry.flip l
                       invFun := SignedIsometry.flip l
                       left_inv := momentum_twice
                       right_inv := momentum_twice }
    norm_map' := flip_norm }

theorem reflected_point (x : Phase l) (z : ℝ) :
    Implementer.flipP l (point x z) = point (SignedIsometry.flip l x) (-z) := by
  apply Point.ext <;> rfl

namespace Adapted
variable (F : Adapted (C.howeSpace D hd) l)

def reversed : Adapted (D.howeSpace C hd.symm) l where
  e := (extendEquiv (momentum l)).trans (F.e.trans (C.swapEquiv D hd))
  real x := by
    simp only [LinearEquiv.trans_apply,extendEquiv_inc]
    change D.homJ C (C.swapEquiv D hd (F.vec (SignedIsometry.flip l x))) = _
    rw [← exchange_real]
    exact congrArg (C.swapEquiv D hd) (F.fixed _)
  quarter x := by
    simp only [LinearEquiv.trans_apply,extendEquiv_inc]
    change C.swapEquiv D hd (F.vec (SignedIsometry.flip l (turn l x))) =
      -D.homL C (C.swapEquiv D hd (F.vec (SignedIsometry.flip l x)))
    rw [flip_turn,vec_neg,vec_turn,neg_neg]
    exact exchange_turn hd _
  metric x y := by
    simp only [LinearEquiv.trans_apply,extendEquiv_inc,exchange_metric]
    exact ((momentum l).inner_map_map x y).symm.trans (F.inner _ _)

theorem reversed_vec (x : Phase l) :
    F.reversed.vec x = C.swapEquiv D hd (F.vec (SignedIsometry.flip l x)) := by
  simp only [vec,reversed,LinearEquiv.trans_apply,extendEquiv_inc]
  rfl

theorem reversed_action (g : C.realGroup) (k : D.realGroup) (x : Phase l) :
    F.reversed.act (pair hd.symm k g) x = SignedIsometry.flip l (F.act (pair hd g k) (SignedIsometry.flip l x)) := by
  apply F.reversed.injective
  rw [act_vec,reversed_vec,reversed_vec,momentum_twice,act_vec,exchange_action]

end Adapted
end BMSZ.Analysis.Symplectic
