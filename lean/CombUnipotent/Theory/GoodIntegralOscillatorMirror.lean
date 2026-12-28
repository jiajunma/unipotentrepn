import CombUnipotent.Theory.GoodIntegralOscillatorSwap

/-! # The induced anti-symplectic map on the two Howe spaces -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open RootDensity ActualMargins ClassicalSpace CompactFrame

namespace Opposite

variable {S T R : ClassicalGroup} {l m : ℕ}

structure Anti {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (C : ClassicalSpace V) (D : ClassicalSpace W) where
  e : V ≃ₗ[ℂ] W
  real : ∀ x, e (C.J x) = D.J (e x)
  grade : ∀ x, e (C.L x) = -D.L (e x)
  form : ∀ x y, D.B (e x) (e y) = -C.B x y

namespace Change

variable (D : Change S T) (R : ClassicalGroup)

def post : (R.V →ₗ[ℂ] S.V) ≃ₗ[ℂ] (R.V →ₗ[ℂ] T.V) :=
  (LinearEquiv.refl ℂ R.V).arrowCongr D.e

theorem post_apply (f : R.V →ₗ[ℂ] S.V) (x) : D.post R f x = D.e (f x) := rfl

theorem trace (f g : R.V →ₗ[ℂ] S.V) :
    (R.space.bilAdjoint T.space (D.post R f)).comp (D.post R g) =
      -((R.space.bilAdjoint S.space f).comp g) := by
  have he : R.space.bilAdjoint T.space (D.post R f) =
      -((R.space.bilAdjoint S.space f).comp D.e.symm.toLinearMap) := by
    symm
    apply R.space.bilAdjoint_unique
    intro x y
    obtain ⟨z,rfl⟩ := D.e.surjective y
    rw [D.post_apply,D.form,LinearMap.neg_apply,map_neg,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,D.e.symm_apply_apply,R.space.bilAdjoint_spec]
  rw [he]
  ext1 x
  simp [post_apply]

def motion (h : R.space.IsHoweDual S.space) (h' : R.space.IsHoweDual T.space) :
    Anti (R.space.howeSpace S.space h) (R.space.howeSpace T.space h') where
  e := D.post R
  real f := by
    change D.post R (R.space.homJ S.space f) = R.space.homJ T.space _
    ext1 x
    rw [post_apply,homJ_apply,map_smul,D.real,homJ_apply,post_apply]
  grade f := by
    change D.post R (R.space.homL S.space f) = -(R.space.homL T.space _)
    ext1 x
    rw [post_apply,homL_apply,D.grade,LinearMap.neg_apply,homL_apply,post_apply]
  form f g := by
    change R.space.homB T.space (D.post R f) (D.post R g) = -R.space.homB S.space f g
    rw [homB_apply,homB_apply,D.trace,map_neg,mul_neg]

theorem action (p : Lift D) (h : R.space.IsHoweDual S.space) (h' : R.space.IsHoweDual T.space)
    (a : R.G) (g : S.G) (f : R.V →ₗ[ℂ] S.V) :
    (D.motion R h h').e ((pair h (R.native.defining.data.rep a)
      (S.native.defining.data.rep g)).val f) =
      (pair h' (R.native.defining.data.rep a) (T.native.defining.data.rep (p.elem g))).val
        ((D.motion R h h').e f) := by
  ext1 x
  exact (p.intertwines g _).symm

end Change
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
