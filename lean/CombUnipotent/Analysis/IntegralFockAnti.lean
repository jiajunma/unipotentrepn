import CombUnipotent.Analysis.IntegralFockFrameCriterion
import CombUnipotent.Analysis.PositiveClassification

/-! # Anti-symplectic isometries from the balanced mate -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

structure SignedIsometry (C : ClassicalSpace V) (s : ℂ) where
  e : V ≃ₗ[ℂ] V
  real : ∀ x, C.J (e x) = e (C.J x)
  grade : ∀ x, e (C.L x) = s • C.L (e x)
  form : ∀ x y, C.B (e x) (e y) = s * C.B x y

namespace SignedIsometry

def identity (C : ClassicalSpace V) : SignedIsometry C 1 :=
  ⟨LinearEquiv.refl _ _,fun _ ↦ rfl,fun x ↦ (one_smul ℂ (C.L x)).symm,
    fun x y ↦ (one_mul (C.B x y)).symm⟩

theorem opposite [FiniteDimensional ℂ V] (h : C.gradingSignature.1 = C.gradingSignature.2) :
    Nonempty (SignedIsometry C (-1)) := by
  have hs : C.gradingSignature = C.opposite.gradingSignature := by
    rw [C.gradingSignature_swap C.opposite C.opposite_S]
    exact Prod.ext h h.symm
  obtain ⟨e,hj,hl,he⟩ := Classification.classify C C.opposite hs rfl rfl
  refine ⟨e,fun x ↦ (hj x).symm,fun x ↦ ?_,fun x y ↦ ?_⟩
  · rw [neg_one_smul]; exact hl x
  rw [neg_one_mul]
  exact neg_eq_iff_eq_neg.mp (he x y)

variable {s : ℂ} (A : SignedIsometry C s) (B : SignedIsometry D (-s))
  [FiniteDimensional ℂ V] (h : C.IsHoweDual D)

theorem adjoint (f : V →ₗ[ℂ] W) :
    C.bilAdjoint D (howeAction (A.e,B.e) f) = -howeAction (B.e,A.e) (C.bilAdjoint D f) := by
  symm
  apply C.bilAdjoint_unique
  intro x y
  obtain ⟨x,rfl⟩ := A.e.surjective x
  obtain ⟨y,rfl⟩ := B.e.surjective y
  rw [LinearMap.neg_apply,map_neg,howeAction_apply,howeAction_apply,A.e.symm_apply_apply,
    B.e.symm_apply_apply,B.form,A.form,C.bilAdjoint_spec,neg_mul]

def motion (hs : s*s = 1) : SignedIsometry (C.howeSpace D h) (-1) where
  e := howeAction (A.e,B.e)
  real f := by
    change C.homJ D _ = howeAction _ (C.homJ D f)
    ext x
    obtain ⟨x,rfl⟩ := A.e.surjective x
    rw [homJ_apply,A.real,howeAction_apply,A.e.symm_apply_apply,B.real,
      howeAction_apply,A.e.symm_apply_apply,homJ_apply,map_smul]
  grade f := by
    rw [neg_one_smul]
    change howeAction _ (C.homL D f) = -(C.homL D _)
    ext x
    obtain ⟨x,rfl⟩ := A.e.surjective x
    have hl : A.e.symm (C.L (A.e x)) = s • C.L x := by
      apply A.e.injective
      rw [A.e.apply_symm_apply,map_smul,A.grade,smul_smul,hs,one_smul]
    rw [howeAction_apply,A.e.symm_apply_apply,homL_apply,B.grade,LinearMap.neg_apply,
      homL_apply,howeAction_apply,hl,map_smul,map_smul,map_smul,neg_smul]
  form f g := by
    change C.homB D _ _ = -1 * C.homB D f g
    rw [homB_apply,homB_apply,A.adjoint B,LinearMap.neg_comp,howeAction_comp,map_neg,
      LinearMap.trace_conj',mul_neg,neg_one_mul]

end SignedIsometry
end BMSZ.Analysis.Symplectic
